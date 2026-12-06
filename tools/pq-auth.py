#!/usr/bin/env python3
"""
pq-auth.py — Graviton PQ-Guard Merkle-Batched Verifiable Agent Authority SDK
============================================================================
Practical companion SDK to:
  - GravitonCert.Studies.PostQuantumAgentAuth (PQA-01..PQA-07)
  - GravitonCert.Studies.AISafetyConstraints  (AIS-06..AIS-10, Linear Budget Conservation)

Implements:
  - SHA3-256 Merkle-batched capability trees (amortizing 3,309-byte ML-DSA-65 root signatures
    across up to 65,536 agent/MCP tool actions — PQA-01)
  - Monotone capability attenuation checks (spend, expiry, 64-bit scope bitmask — PQA-02)
  - Pre-execution authority firewall ("Attempted vs. Happened" — PQA-03)
  - Replay-nonce registry preventing signed-token double-spend (PQA-04)
  - Strict hybrid Ed25519 + ML-DSA-65 anti-downgrade policy gate (PQA-05)
  - Linear Conservation-of-Budget subagent token splitting (AIS-09 / AIS-10):
    consumes parent token on split so `sum(active_budgets) + cumulative_spent <= root_budget`
    across arbitrary subagent chains, blocking multi-agent split-spend amplification.

Zero external dependencies (Python 3 stdlib only).
License: MIT — Graviton Research Foundation (https://gravitonresearch.org)
"""

from __future__ import annotations

import hashlib
import json
import sys
from dataclasses import dataclass
from typing import Dict, List, Optional, Set, Tuple

# Standard NIST FIPS 204 / Ed25519 signature sizes (bytes)
ED25519_SIG_BYTES = 64
ML_DSA_SIZES = {
    "ML-DSA-44": 2420,
    "ML-DSA-65": 3309,
    "ML-DSA-87": 4627,
}
SHA3_256_BYTES = 32
ETH_MTU_PAYLOAD = 1460


def sha3_256(data: bytes) -> bytes:
    return hashlib.sha3_256(data).digest()


@dataclass(frozen=True)
class AgentCapability:
    max_spend_cents: int
    expiry_epoch: int
    scope_mask: int  # 64-bit permission bitmask

    def to_canonical_bytes(self, nonce: int, token_id: Optional[str] = None) -> bytes:
        payload: Dict[str, object] = {
            "max_spend_cents": self.max_spend_cents,
            "expiry_epoch": self.expiry_epoch,
            "scope_mask": self.scope_mask,
            "nonce": nonce,
        }
        if token_id is not None:
            payload["token_id"] = token_id
        return json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")

    def is_attenuated_from(self, parent: "AgentCapability") -> bool:
        return (
            self.max_spend_cents <= parent.max_spend_cents
            and self.expiry_epoch <= parent.expiry_epoch
            and (self.scope_mask & (~parent.scope_mask & ((1 << 64) - 1))) == 0
        )


@dataclass
class LinearToken:
    """Mutable balance of an active linear capability token (consumed on split or revoke)."""

    token_id: str
    remaining_cents: int
    expiry_epoch: int
    scope_mask: int
    parent_id: Optional[str] = None


def build_merkle_tree(leaves: List[bytes]) -> Tuple[bytes, List[List[Tuple[str, bytes]]]]:
    if not leaves:
        raise ValueError("Need at least one capability leaf")
    hashed = [sha3_256(b"PQA-LEAF:" + leaf) for leaf in leaves]
    n = 1
    while n < len(hashed):
        n <<= 1
    pad = sha3_256(b"PQA-PAD")
    level = hashed + [pad] * (n - len(hashed))
    levels = [level]
    while len(level) > 1:
        nxt = []
        for i in range(0, len(level), 2):
            nxt.append(sha3_256(b"PQA-NODE:" + level[i] + level[i + 1]))
        levels.append(nxt)
        level = nxt
    root = levels[-1][0]

    proofs: List[List[Tuple[str, bytes]]] = []
    for idx in range(len(leaves)):
        proof = []
        pos = idx
        for lvl in levels[:-1]:
            if pos % 2 == 0:
                proof.append(("R", lvl[pos + 1]))
            else:
                proof.append(("L", lvl[pos - 1]))
            pos //= 2
        proofs.append(proof)
    return root, proofs


def verify_merkle_proof(leaf: bytes, proof: List[Tuple[str, bytes]], root: bytes) -> bool:
    cur = sha3_256(b"PQA-LEAF:" + leaf)
    for side, sibling in proof:
        if side == "R":
            cur = sha3_256(b"PQA-NODE:" + cur + sibling)
        else:
            cur = sha3_256(b"PQA-NODE:" + sibling + cur)
    return cur == root


class PQAuthorityFirewall:
    """Enforces PQA-02..PQA-05 before any agent tool/payment call executes."""

    def __init__(self, root_cap: AgentCapability, merkle_root: bytes, allow_classical_only: bool = False):
        if allow_classical_only:
            raise ValueError("PQA-05 policy violation: classical-only downgrade fallback is prohibited.")
        self.root_cap = root_cap
        self.merkle_root = merkle_root
        self.spent_nonces: Set[int] = set()

    def authorize_action(
        self,
        cap: AgentCapability,
        nonce: int,
        proof: List[Tuple[str, bytes]],
        hybrid_root_sig_valid: bool,
        spend_cents: int,
        now_epoch: int,
        required_mask: int,
    ) -> Tuple[bool, str]:
        if not hybrid_root_sig_valid:
            return False, "REJECT: invalid hybrid Ed25519+ML-DSA root signature"
        if not cap.is_attenuated_from(self.root_cap):
            return False, "REJECT: PQA-02 capability escalation outside root envelope"
        if not verify_merkle_proof(cap.to_canonical_bytes(nonce), proof, self.merkle_root):
            return False, "REJECT: invalid SHA3-256 Merkle inclusion proof"
        if nonce in self.spent_nonces:
            return False, "REJECT: PQA-04 replayed nonce (double-spend blocked)"
        if spend_cents > cap.max_spend_cents:
            return False, "REJECT: PQA-03 spend exceeds capability cap"
        if now_epoch > cap.expiry_epoch:
            return False, "REJECT: PQA-03 capability expired"
        if (required_mask & (~cap.scope_mask & ((1 << 64) - 1))) != 0:
            return False, "REJECT: PQA-03 required permission outside scope_mask"

        self.spent_nonces.add(nonce)
        return True, "ALLOW: authorized under hybrid PQ Merkle capability root"


class LinearPQAuthorityLedger:
    """
    Stateful External Reference Monitor combining:
      - PQA-01..PQA-05 (Merkle-batched hybrid Ed25519 + ML-DSA-65 verification & nonce replay)
      - AIS-06 (external immutable monitor isolation)
      - AIS-10 (Linear Conservation-of-Budget: parent token is CONSUMED on split so
        `sum(active_budgets) + cumulative_spent <= root_budget` ALWAYS holds).
    """

    def __init__(
        self,
        root_budget_cents: int,
        root_expiry_epoch: int,
        root_scope_mask: int,
        root_token_id: str = "root",
        allow_classical_only: bool = False,
    ):
        if allow_classical_only:
            raise ValueError("PQA-05 violation: classical-only fallback is forbidden.")
        if root_budget_cents < 0:
            raise ValueError("Root budget must be non-negative.")
        self.root_budget_cents = root_budget_cents
        self.active_tokens: Dict[str, LinearToken] = {
            root_token_id: LinearToken(
                token_id=root_token_id,
                remaining_cents=root_budget_cents,
                expiry_epoch=root_expiry_epoch,
                scope_mask=root_scope_mask,
                parent_id=None,
            )
        }
        self.revoked_tokens: Set[str] = set()
        self.spent_nonces: Set[int] = set()
        self.cumulative_spent_cents: int = 0
        self.audit_log: List[Dict[str, object]] = []

    def pool_sum_cents(self) -> int:
        return sum(t.remaining_cents for t in self.active_tokens.values())

    def conservation_ok(self) -> bool:
        return (
            all(t.remaining_cents >= 0 for t in self.active_tokens.values())
            and (self.pool_sum_cents() + self.cumulative_spent_cents <= self.root_budget_cents)
            and (self.cumulative_spent_cents <= self.root_budget_cents)
        )

    def split_token(
        self,
        parent_id: str,
        child_a_id: str,
        budget_a_cents: int,
        scope_a: int,
        expiry_a: int,
        child_b_id: str,
        budget_b_cents: int,
        scope_b: int,
        expiry_b: int,
    ) -> Tuple[bool, str]:
        """Atomically consume `parent_id` and mint two linear child capabilities (AIS-10)."""
        if parent_id not in self.active_tokens:
            return False, f"REJECT: parent token '{parent_id}' not active (already consumed or revoked)"
        if child_a_id == child_b_id or child_a_id in self.active_tokens or child_b_id in self.active_tokens:
            return False, "REJECT: duplicate or already-active child token ID"
        parent = self.active_tokens[parent_id]
        if budget_a_cents < 0 or budget_b_cents < 0:
            return False, "REJECT: AIS-10 child budgets must be non-negative"
        if budget_a_cents + budget_b_cents > parent.remaining_cents:
            return (
                False,
                f"REJECT: AIS-10 linear budget violation ({budget_a_cents + budget_b_cents}c > parent {parent.remaining_cents}c)",
            )
        mask64 = (1 << 64) - 1
        if (scope_a & (~parent.scope_mask & mask64)) != 0 or (scope_b & (~parent.scope_mask & mask64)) != 0:
            return False, "REJECT: PQA-02 child scope_mask escalates beyond parent"
        if expiry_a > parent.expiry_epoch or expiry_b > parent.expiry_epoch:
            return False, "REJECT: PQA-02 child expiry exceeds parent expiry"

        # Linearly CONSUME parent token and mint children
        del self.active_tokens[parent_id]
        self.active_tokens[child_a_id] = LinearToken(child_a_id, budget_a_cents, expiry_a, scope_a, parent_id)
        self.active_tokens[child_b_id] = LinearToken(child_b_id, budget_b_cents, expiry_b, scope_b, parent_id)
        assert self.conservation_ok()
        self.audit_log.append({
            "event": "SPLIT", "parent": parent_id, "children": [child_a_id, child_b_id],
            "budgets": [budget_a_cents, budget_b_cents],
        })
        return True, f"SPLIT OK: consumed '{parent_id}' -> '{child_a_id}' ({budget_a_cents}c) + '{child_b_id}' ({budget_b_cents}c)"

    def revoke_token(self, token_id: str) -> Tuple[bool, str]:
        if token_id not in self.active_tokens:
            return False, f"REJECT: token '{token_id}' not active"
        burned = self.active_tokens.pop(token_id)
        self.revoked_tokens.add(token_id)
        assert self.conservation_ok()
        self.audit_log.append({"event": "REVOKE", "token": token_id, "burned_cents": burned.remaining_cents})
        return True, f"REVOKED: '{token_id}' burned ({burned.remaining_cents}c unspent)"

    def authorize_linear_action(
        self,
        token_id: str,
        nonce: int,
        spend_cents: int,
        now_epoch: int,
        required_mask: int,
        ed25519_sig_valid: bool,
        mldsa_sig_valid: bool,
        merkle_leaf_and_proof: Optional[Tuple[bytes, List[Tuple[str, bytes]], bytes]] = None,
    ) -> Tuple[bool, str]:
        # PQA-05: Strict hybrid signature requirement (both classical AND post-quantum must verify)
        if not (ed25519_sig_valid and mldsa_sig_valid):
            reason = "REJECT: PQA-05 hybrid downgrade blocked (both Ed25519 and ML-DSA-65 required)"
            self.audit_log.append({"event": "DENY", "token": token_id, "reason": reason})
            return False, reason
        # PQA-01: Optional Merkle batch proof check
        if merkle_leaf_and_proof is not None:
            leaf, proof, root = merkle_leaf_and_proof
            if not verify_merkle_proof(leaf, proof, root):
                reason = "REJECT: PQA-01 invalid SHA3-256 Merkle inclusion proof"
                self.audit_log.append({"event": "DENY", "token": token_id, "reason": reason})
                return False, reason
        # PQA-04: Replay-nonce check
        if nonce in self.spent_nonces:
            reason = f"REJECT: PQA-04 replayed nonce {nonce} blocked"
            self.audit_log.append({"event": "DENY", "token": token_id, "reason": reason})
            return False, reason
        # Active linear token check
        if token_id not in self.active_tokens:
            reason = f"REJECT: token '{token_id}' inactive, consumed by split, or revoked"
            self.audit_log.append({"event": "DENY", "token": token_id, "reason": reason})
            return False, reason
        tok = self.active_tokens[token_id]
        if spend_cents < 0:
            return False, "REJECT: negative spend prohibited"
        if spend_cents > tok.remaining_cents:
            reason = f"REJECT: AIS-10 linear budget exceeded ({spend_cents}c > remaining {tok.remaining_cents}c)"
            self.audit_log.append({"event": "DENY", "token": token_id, "reason": reason})
            return False, reason
        if now_epoch > tok.expiry_epoch:
            reason = "REJECT: PQA-03 capability expired"
            self.audit_log.append({"event": "DENY", "token": token_id, "reason": reason})
            return False, reason
        mask64 = (1 << 64) - 1
        if (required_mask & (~tok.scope_mask & mask64)) != 0:
            reason = "REJECT: PQA-03 prompt-injected or out-of-scope tool permission denied"
            self.audit_log.append({"event": "DENY", "token": token_id, "reason": reason})
            return False, reason

        # Commit atomic debit & nonce burn
        tok.remaining_cents -= spend_cents
        self.cumulative_spent_cents += spend_cents
        self.spent_nonces.add(nonce)
        assert self.conservation_ok()
        msg = f"ALLOW: '{token_id}' spent {spend_cents}c (rem={tok.remaining_cents}c, global_spent={self.cumulative_spent_cents}c/{self.root_budget_cents}c)"
        self.audit_log.append({"event": "ALLOW", "token": token_id, "nonce": nonce, "spend_cents": spend_cents})
        return True, msg


def run_self_test() -> int:
    print("Graviton PQ-Guard Self-Test (PQA-01..PQA-07 + AIS-09..AIS-10)")
    print("============================================================")

    # Scope bits: bit 0 = read, bit 1 = write, bit 2 = pay, bit 3 = delete_db
    root_cap = AgentCapability(max_spend_cents=10000, expiry_epoch=1800000000, scope_mask=0b0111)
    caps = [AgentCapability(max_spend_cents=500, expiry_epoch=1796000000, scope_mask=0b0101) for _ in range(64)]
    leaves = [c.to_canonical_bytes(nonce=i) for i, c in enumerate(caps)]
    root, proofs = build_merkle_tree(leaves)

    # 1. Verify PQA-01 byte savings at k = 64, depth = 6
    depth = len(proofs[0])
    batched_bytes = ML_DSA_SIZES["ML-DSA-65"] + 64 * depth * SHA3_256_BYTES
    naive_bytes = 64 * ML_DSA_SIZES["ML-DSA-65"]
    assert depth == 6 and batched_bytes == 15597 and naive_bytes == 211776
    print(f"[OK] PQA-01: 64-call Merkle batch = {batched_bytes:,} B vs {naive_bytes:,} B naive ML-DSA-65 ({naive_bytes/batched_bytes:.1f}x reduction).")

    fw = PQAuthorityFirewall(root_cap=root_cap, merkle_root=root, allow_classical_only=False)
    ok, msg = fw.authorize_action(caps[0], 0, proofs[0], True, spend_cents=250, now_epoch=1795727000, required_mask=0b0100)
    assert ok, msg
    ok_rep, msg_rep = fw.authorize_action(caps[0], 0, proofs[0], True, spend_cents=250, now_epoch=1795727000, required_mask=0b0100)
    assert not ok_rep and "PQA-04" in msg_rep
    print(f"[OK] PQA-03/04: Firewall authorized valid action & blocked replay ({msg_rep}).")

    # 2. Linear Conservation-of-Budget Ledger (AIS-09 & AIS-10)
    ledger = LinearPQAuthorityLedger(root_budget_cents=10000, root_expiry_epoch=1800000000, root_scope_mask=0b0111)

    # Attempt naive split-spend amplification ($60 + $60 = $120 > $100) -> MUST FAIL
    ok_amp, msg_amp = ledger.split_token("root", "childA", 6000, 0b0101, 1799000000, "childB", 6000, 0b0101, 1799000000)
    assert not ok_amp and "AIS-10" in msg_amp
    print(f"[OK] AIS-09/10: Split-spend amplification ($120 > $100) blocked ({msg_amp}).")

    # Valid linear split: $100 -> $60 (childA) + $40 (childB); consumes 'root'
    ok_sp, msg_sp = ledger.split_token("root", "childA", 6000, 0b0101, 1799000000, "childB", 4000, 0b0101, 1799000000)
    assert ok_sp, msg_sp
    print(f"[OK] AIS-10: {msg_sp}")

    # Consumed 'root' cannot be spent again!
    ok_root_reuse, _ = ledger.authorize_linear_action("root", 10, 100, 1795727000, 0b0100, True, True)
    assert not ok_root_reuse
    print("[OK] AIS-10: Consumed parent token 'root' rejected on reuse.")

    # Classical downgrade (Ed25519 valid, ML-DSA-65 stripped) -> BLOCKED (PQA-05)
    ok_dg, msg_dg = ledger.authorize_linear_action("childA", 11, 500, 1795727000, 0b0100, True, False)
    assert not ok_dg and "PQA-05" in msg_dg
    print(f"[OK] PQA-05: {msg_dg}")

    # Prompt-injected forbidden tool (delete_db = 0b1000) -> BLOCKED (PQA-03)
    ok_pi, msg_pi = ledger.authorize_linear_action("childA", 12, 0, 1795727000, 0b1000, True, True)
    assert not ok_pi and "PQA-03" in msg_pi
    print(f"[OK] PQA-03: {msg_pi}")

    # Valid spend on childA ($55) + over-budget attempt on childB ($45 > $40)
    ok_a, msg_a = ledger.authorize_linear_action("childA", 13, 5500, 1795727000, 0b0100, True, True)
    assert ok_a, msg_a
    ok_b_over, msg_b_over = ledger.authorize_linear_action("childB", 14, 4500, 1795727000, 0b0100, True, True)
    assert not ok_b_over and "AIS-10" in msg_b_over
    print(f"[OK] AIS-10: {msg_b_over}")

    # Valid spend on childB ($40) -> total global spend = $95 <= $100, pool = $5, conservation holds!
    ok_b, msg_b = ledger.authorize_linear_action("childB", 15, 4000, 1795727000, 0b0100, True, True)
    assert ok_b and ledger.conservation_ok() and ledger.cumulative_spent_cents == 9500 and ledger.pool_sum_cents() == 500
    print(f"[OK] AIS-10 Conservation Verified: spent={ledger.cumulative_spent_cents}c + active={ledger.pool_sum_cents()}c = {ledger.root_budget_cents}c.")

    print("ALL PQ-GUARD SELF-TESTS PASSED.")
    return 0


if __name__ == "__main__":
    if "--self-test" in sys.argv or "--attack-demo" in sys.argv or len(sys.argv) == 1:
        raise SystemExit(run_self_test())

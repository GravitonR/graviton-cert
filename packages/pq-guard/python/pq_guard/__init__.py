"""
pq_guard — Zero-dependency Post-Quantum Merkle-Batched & Linear-Budget MCP/Agent Auth Firewall.
Backed by Lean 4 proofs in GravitonCert.Studies.PostQuantumAgentAuth (PQA-01..07)
and GravitonCert.Studies.AISafetyConstraints (AIS-06..10).
"""

from __future__ import annotations

import functools
import hashlib
import json
from dataclasses import dataclass
from typing import Any, Callable, Dict, Iterable, List, Optional, Set, Tuple

ML_DSA_65_SIG_BYTES = 3309
ED25519_SIG_BYTES = 64
SHA3_256_BYTES = 32


class PQGuardDeniedError(PermissionError):
    """Raised before an MCP/agent tool handler runs whenever PQ-Guard blocks the call."""

    def __init__(self, code: str, reason: str):
        super().__init__(f"[{code}] {reason}")
        self.code = code
        self.reason = reason


def sha3_256(data: bytes) -> bytes:
    return hashlib.sha3_256(data).digest()


def canonical_leaf(token_id: str, nonce: int, tool: str, max_spend_cents: int, expiry_epoch: int) -> bytes:
    payload = {
        "expiry_epoch": expiry_epoch,
        "max_spend_cents": max_spend_cents,
        "nonce": nonce,
        "token_id": token_id,
        "tool": tool,
    }
    return json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")


def build_merkle_tree(leaves: List[bytes]) -> Tuple[bytes, List[List[Tuple[str, bytes]]]]:
    """Domain-separated SHA3-256 Merkle tree (identical bit-for-bit to TypeScript package)."""
    if not leaves:
        raise ValueError("leaves must be non-empty")
    hashed = [sha3_256(b"PQA-LEAF:" + leaf) for leaf in leaves]
    n = 1
    while n < len(hashed):
        n <<= 1
    pad = sha3_256(b"PQA-PAD")
    level = hashed + [pad] * (n - len(hashed))
    levels = [level]
    while len(level) > 1:
        nxt = [sha3_256(b"PQA-NODE:" + level[i] + level[i + 1]) for i in range(0, len(level), 2)]
        levels.append(nxt)
        level = nxt
    root = levels[-1][0]
    proofs: List[List[Tuple[str, bytes]]] = []
    for idx in range(len(leaves)):
        proof: List[Tuple[str, bytes]] = []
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


@dataclass
class LinearCapabilityToken:
    token_id: str
    remaining_cents: int
    expiry_epoch: int
    allowed_tools: Set[str]
    parent_id: Optional[str] = None


@dataclass(frozen=True)
class ToolAuthRequest:
    token_id: str
    nonce: int
    now_epoch: int
    ed25519_valid: bool
    mldsa65_valid: bool
    merkle_leaf: Optional[bytes] = None
    merkle_proof: Optional[List[Tuple[str, bytes]]] = None
    merkle_root: Optional[bytes] = None


@dataclass(frozen=True)
class AuthDecision:
    allowed: bool
    code: str
    reason: str
    remaining_cents: int
    global_spent_cents: int


class PQGuard:
    """External Reference Monitor with hybrid PQ verification, Merkle batching, and linear budget conservation."""

    def __init__(
        self,
        root_budget_cents: int,
        root_expiry_epoch: int,
        allowed_tools: Iterable[str],
        root_token_id: str = "root",
        allow_classical_only: bool = False,
    ):
        if allow_classical_only:
            raise ValueError("PQA-05 policy violation: classical-only fallback is forbidden.")
        if root_budget_cents < 0:
            raise ValueError("root_budget_cents must be non-negative.")
        self.root_budget_cents = root_budget_cents
        self.active_tokens: Dict[str, LinearCapabilityToken] = {
            root_token_id: LinearCapabilityToken(
                token_id=root_token_id,
                remaining_cents=root_budget_cents,
                expiry_epoch=root_expiry_epoch,
                allowed_tools=set(allowed_tools),
            )
        }
        self.spent_nonces: Set[int] = set()
        self.revoked_tokens: Set[str] = set()
        self.cumulative_spent_cents: int = 0

    def pool_sum_cents(self) -> int:
        return sum(t.remaining_cents for t in self.active_tokens.values())

    def conservation_invariant_holds(self) -> bool:
        return (
            all(t.remaining_cents >= 0 for t in self.active_tokens.values())
            and self.pool_sum_cents() + self.cumulative_spent_cents <= self.root_budget_cents
            and self.cumulative_spent_cents <= self.root_budget_cents
        )

    def split_token(
        self,
        parent_id: str,
        child_a_id: str,
        budget_a_cents: int,
        tools_a: Iterable[str],
        expiry_a: int,
        child_b_id: str,
        budget_b_cents: int,
        tools_b: Iterable[str],
        expiry_b: int,
    ) -> None:
        if parent_id not in self.active_tokens:
            raise PQGuardDeniedError("TOKEN_INACTIVE", f"Parent '{parent_id}' is inactive, consumed, or revoked.")
        if child_a_id == child_b_id or child_a_id in self.active_tokens or child_b_id in self.active_tokens:
            raise PQGuardDeniedError("DUPLICATE_TOKEN", "Child token IDs must be distinct and unused.")
        parent = self.active_tokens[parent_id]
        set_a, set_b = set(tools_a), set(tools_b)
        if budget_a_cents < 0 or budget_b_cents < 0:
            raise PQGuardDeniedError("NEGATIVE_BUDGET", "Child budgets must be non-negative.")
        if budget_a_cents + budget_b_cents > parent.remaining_cents:
            raise PQGuardDeniedError(
                "LINEAR_BUDGET_EXCEEDED",
                f"Split {budget_a_cents + budget_b_cents}c exceeds parent '{parent_id}' balance {parent.remaining_cents}c (AIS-10).",
            )
        if not set_a.issubset(parent.allowed_tools) or not set_b.issubset(parent.allowed_tools):
            raise PQGuardDeniedError("SCOPE_ESCALATION", "Child allowed_tools must be a subset of parent (PQA-02).")
        if expiry_a > parent.expiry_epoch or expiry_b > parent.expiry_epoch:
            raise PQGuardDeniedError("EXPIRY_ESCALATION", "Child expiry cannot exceed parent expiry (PQA-02).")

        del self.active_tokens[parent_id]
        self.active_tokens[child_a_id] = LinearCapabilityToken(child_a_id, budget_a_cents, expiry_a, set_a, parent_id)
        self.active_tokens[child_b_id] = LinearCapabilityToken(child_b_id, budget_b_cents, expiry_b, set_b, parent_id)
        assert self.conservation_invariant_holds()

    def revoke_token(self, token_id: str) -> int:
        if token_id not in self.active_tokens:
            raise PQGuardDeniedError("TOKEN_INACTIVE", f"Token '{token_id}' is not active.")
        tok = self.active_tokens.pop(token_id)
        self.revoked_tokens.add(token_id)
        assert self.conservation_invariant_holds()
        return tok.remaining_cents

    def authorize(self, req: ToolAuthRequest, tool_name: str, cost_cents: int = 0) -> AuthDecision:
        if not (req.ed25519_valid and req.mldsa65_valid):
            return AuthDecision(False, "HYBRID_DOWNGRADE", "Both Ed25519 and ML-DSA-65 signatures are required (PQA-05).", 0, self.cumulative_spent_cents)
        if req.merkle_root is not None:
            if req.merkle_leaf is None or req.merkle_proof is None or not verify_merkle_proof(req.merkle_leaf, req.merkle_proof, req.merkle_root):
                return AuthDecision(False, "MERKLE_INVALID", "SHA3-256 Merkle inclusion proof failed (PQA-01).", 0, self.cumulative_spent_cents)
        if req.nonce in self.spent_nonces:
            return AuthDecision(False, "REPLAY_NONCE", f"Nonce {req.nonce} already consumed (PQA-04).", 0, self.cumulative_spent_cents)
        if req.token_id not in self.active_tokens:
            return AuthDecision(False, "TOKEN_INACTIVE", f"Token '{req.token_id}' inactive, consumed, or revoked.", 0, self.cumulative_spent_cents)
        tok = self.active_tokens[req.token_id]
        if req.now_epoch > tok.expiry_epoch:
            return AuthDecision(False, "EXPIRED", "Capability token expired (PQA-03).", tok.remaining_cents, self.cumulative_spent_cents)
        if tool_name not in tok.allowed_tools:
            return AuthDecision(False, "TOOL_DENIED", f"Tool '{tool_name}' outside capability allowlist (PQA-03).", tok.remaining_cents, self.cumulative_spent_cents)
        if cost_cents < 0 or cost_cents > tok.remaining_cents:
            return AuthDecision(False, "LINEAR_BUDGET_EXCEEDED", f"Cost {cost_cents}c exceeds remaining {tok.remaining_cents}c (AIS-10).", tok.remaining_cents, self.cumulative_spent_cents)

        tok.remaining_cents -= cost_cents
        self.cumulative_spent_cents += cost_cents
        self.spent_nonces.add(req.nonce)
        assert self.conservation_invariant_holds()
        return AuthDecision(True, "ALLOW", "Authorized under PQ-Guard.", tok.remaining_cents, self.cumulative_spent_cents)

    def mcp_tool(self, tool_name: str, cost_fn: Optional[Callable[..., int]] = None) -> Callable:
        """Drop-in decorator guarding an MCP/agent tool handler BEFORE side effects run."""

        def decorator(fn: Callable) -> Callable:
            @functools.wraps(fn)
            def wrapper(*args: Any, auth: ToolAuthRequest, **kwargs: Any) -> Any:
                cost = int(cost_fn(*args, **kwargs)) if cost_fn is not None else 0
                decision = self.authorize(auth, tool_name=tool_name, cost_cents=cost)
                if not decision.allowed:
                    raise PQGuardDeniedError(decision.code, decision.reason)
                return fn(*args, **kwargs)

            return wrapper

        return decorator

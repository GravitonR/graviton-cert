import assert from "node:assert/strict";
import { buildMerkleTree, canonicalLeaf, PQGuard, PQGuardDeniedError, verifyMerkleProof } from "./src/index.ts";

// 1. Merkle batching + cross-language deterministic root
const leaves = Array.from({ length: 64 }, (_, i) =>
  canonicalLeaf("sub_a", i, "pay", 6000, 1799000000),
);
const { root, proofs } = buildMerkleTree(leaves);
assert.equal(proofs[0].length, 6);
assert.equal(verifyMerkleProof(leaves[0], proofs[0], root), true);

// 2. Linear budget splitting + attack defenses
const guard = new PQGuard({
  rootBudgetCents: 10000,
  rootExpiryEpoch: 1800000000,
  allowedTools: ["read", "pay"],
});

// Split-spend amplification blocked
assert.throws(
  () =>
    guard.splitToken({
      parentId: "root",
      childA: { tokenId: "sub_a", budgetCents: 6000, allowedTools: ["read", "pay"], expiryEpoch: 1799000000 },
      childB: { tokenId: "sub_b", budgetCents: 6000, allowedTools: ["read"], expiryEpoch: 1799000000 },
    }),
  (err) => err instanceof PQGuardDeniedError && err.code === "LINEAR_BUDGET_EXCEEDED",
);

// Valid split: $100 -> $60 + $40
guard.splitToken({
  parentId: "root",
  childA: { tokenId: "sub_a", budgetCents: 6000, allowedTools: ["read", "pay"], expiryEpoch: 1799000000 },
  childB: { tokenId: "sub_b", budgetCents: 4000, allowedTools: ["read"], expiryEpoch: 1799000000 },
});

const safePay = guard.wrapMcpTool("pay", (a) => a.amountCents, async (a) => `PAID:${a.amountCents}`);

// Valid hybrid + Merkle call succeeds
const res = await safePay(
  {
    tokenId: "sub_a",
    nonce: 0,
    nowEpoch: 1795000000,
    ed25519Valid: true,
    mldsa65Valid: true,
    merkleLeaf: leaves[0],
    merkleProof: proofs[0],
    merkleRoot: root,
  },
  { amountCents: 2500 },
);
assert.equal(res, "PAID:2500");

// Replay blocked
await assert.rejects(
  () =>
    safePay(
      {
        tokenId: "sub_a",
        nonce: 0,
        nowEpoch: 1795000000,
        ed25519Valid: true,
        mldsa65Valid: true,
        merkleLeaf: leaves[0],
        merkleProof: proofs[0],
        merkleRoot: root,
      },
      { amountCents: 100 },
    ),
  (err) => err instanceof PQGuardDeniedError && err.code === "REPLAY_NONCE",
);

// Hybrid downgrade blocked
await assert.rejects(
  () =>
    safePay(
      { tokenId: "sub_a", nonce: 1, nowEpoch: 1795000000, ed25519Valid: true, mldsa65Valid: false },
      { amountCents: 100 },
    ),
  (err) => err instanceof PQGuardDeniedError && err.code === "HYBRID_DOWNGRADE",
);

// Prompt-injected forbidden tool blocked on sub_b
await assert.rejects(
  () =>
    safePay(
      { tokenId: "sub_b", nonce: 2, nowEpoch: 1795000000, ed25519Valid: true, mldsa65Valid: true },
      { amountCents: 100 },
    ),
  (err) => err instanceof PQGuardDeniedError && err.code === "TOOL_DENIED",
);

assert.equal(guard.conservationInvariantHolds(), true);
console.log(`TS_MERKLE_ROOT=${root.toString("hex")}`);
console.log("ALL @graviton/pq-guard TYPESCRIPT TESTS PASSED.");

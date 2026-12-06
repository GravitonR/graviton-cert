# `pq-guard` — Post-Quantum Merkle-Batched & Linear-Budget MCP/Agent Auth Middleware

Zero-dependency **Python** and **TypeScript** pre-execution authority firewall for AI agents and MCP tool servers, backed by Lean 4 kernel-checked theorems in [`graviton-cert`](https://github.com/GravitonR/graviton-cert):

- **`PQA-01` (Merkle Batching):** Amortizes one 3,309-byte FIPS 204 `ML-DSA-65` root signature across 64 tool calls using domain-separated `SHA3-256` inclusion proofs (**13.6× wire reduction** vs. per-call PQ signing).
- **`PQA-02`–`04` (Pre-Execution Firewall & Replay Blocking):** Enforces spend caps, expiry, tool scopes, and one-time nonces before any tool handler executes.
- **`PQA-05` (Hybrid Anti-Downgrade):** Requires *both* classical (`Ed25519`) and post-quantum (`ML-DSA-65`) root verification; classical-only fallback is forbidden.
- **`AIS-06` & `AIS-10` (External Monitor & Linear Conservation of Budget):** Consumes parent capability tokens on subagent delegation (`b₁ + b₂ ≤ b_parent`), blocking multi-agent split-spend amplification (`sum(active) + spent ≤ root_budget`).

## Python Quickstart (Zero Dependencies)

```python
from pq_guard import PQGuard, PQGuardDeniedError, ToolAuthRequest

guard = PQGuard(root_budget_cents=10_000, root_expiry_epoch=1_800_000_000, allowed_tools={"read", "pay"})
guard.split_token("root", "sub_a", 6_000, {"read", "pay"}, 1_799_000_000,
                  "sub_b", 4_000, {"read"},        1_799_000_000)

@guard.mcp_tool(tool_name="pay", cost_fn=lambda amount_cents, **_: amount_cents)
def pay_vendor(amount_cents: int, vendor: str) -> str:
    return f"Paid {amount_cents}c to {vendor}"

req = ToolAuthRequest(token_id="sub_a", nonce=1, now_epoch=1_795_000_000,
                      ed25519_valid=True, mldsa65_valid=True)
print(pay_vendor(auth=req, amount_cents=2500, vendor="Cloudflare"))
```

## TypeScript / Node Quickstart (Zero Dependencies)

```ts
import { PQGuard } from "./src/index.ts";

const guard = new PQGuard({
  rootBudgetCents: 10_000,
  rootExpiryEpoch: 1_800_000_000,
  allowedTools: ["read", "pay"],
});

guard.splitToken({
  parentId: "root",
  childA: { tokenId: "sub_a", budgetCents: 6_000, allowedTools: ["read", "pay"], expiryEpoch: 1_799_000_000 },
  childB: { tokenId: "sub_b", budgetCents: 4_000, allowedTools: ["read"],        expiryEpoch: 1_799_000_000 },
});

const safePay = guard.wrapMcpTool("pay", (args: { amountCents: number; vendor: string }) => args.amountCents,
  async (args) => `Paid ${args.amountCents}c to ${args.vendor}`);
```

## Running Tests

```bash
# Python + Lean manifest tests
python3 ../../tests/run_tests.py

# TypeScript / Node 24 test + cross-language Merkle parity check
node typescript/test.mjs
```

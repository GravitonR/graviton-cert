/**
 * @graviton/pq-guard — Zero-dependency Post-Quantum Merkle-Batched & Linear-Budget
 * MCP / AI Agent Authority Middleware (Node.js / TypeScript).
 *
 * Backed by Lean 4 proofs in GravitonCert.Studies.PostQuantumAgentAuth (PQA-01..07)
 * and GravitonCert.Studies.AISafetyConstraints (AIS-06..10).
 */

import { createHash } from "node:crypto";

export const ML_DSA_65_SIG_BYTES = 3309;
export const ED25519_SIG_BYTES = 64;
export const SHA3_256_BYTES = 32;

export type ProofStep = { side: "L" | "R"; sibling: Buffer };

export interface LinearCapabilityToken {
  tokenId: string;
  remainingCents: number;
  expiryEpoch: number;
  allowedTools: Set<string>;
  parentId: string | null;
}

export interface ToolAuthRequest {
  tokenId: string;
  nonce: number;
  nowEpoch: number;
  ed25519Valid: boolean;
  mldsa65Valid: boolean;
  merkleLeaf?: Buffer;
  merkleProof?: ProofStep[];
  merkleRoot?: Buffer;
}

export interface AuthDecision {
  allowed: boolean;
  code: string;
  reason: string;
  remainingCents: number;
  globalSpentCents: number;
}

export class PQGuardDeniedError extends Error {
  public readonly code: string;
  constructor(code: string, reason: string) {
    super(`[${code}] ${reason}`);
    this.name = "PQGuardDeniedError";
    this.code = code;
  }
}

export function sha3_256(data: Buffer): Buffer {
  return createHash("sha3-256").update(data).digest();
}

export function canonicalLeaf(
  tokenId: string,
  nonce: number,
  tool: string,
  maxSpendCents: number,
  expiryEpoch: number,
): Buffer {
  const payload = {
    expiry_epoch: expiryEpoch,
    max_spend_cents: maxSpendCents,
    nonce,
    token_id: tokenId,
    tool,
  };
  return Buffer.from(JSON.stringify(payload), "utf-8");
}

export function buildMerkleTree(leaves: Buffer[]): { root: Buffer; proofs: ProofStep[][] } {
  if (leaves.length === 0) throw new Error("leaves must be non-empty");
  const leafPrefix = Buffer.from("PQA-LEAF:", "utf-8");
  const nodePrefix = Buffer.from("PQA-NODE:", "utf-8");
  const pad = sha3_256(Buffer.from("PQA-PAD", "utf-8"));

  const hashed = leaves.map((leaf) => sha3_256(Buffer.concat([leafPrefix, leaf])));
  let n = 1;
  while (n < hashed.length) n <<= 1;
  let level: Buffer[] = [...hashed];
  while (level.length < n) level.push(pad);

  const levels: Buffer[][] = [level];
  while (level.length > 1) {
    const next: Buffer[] = [];
    for (let i = 0; i < level.length; i += 2) {
      next.push(sha3_256(Buffer.concat([nodePrefix, level[i], level[i + 1]])));
    }
    levels.push(next);
    level = next;
  }

  const root = levels[levels.length - 1][0];
  const proofs: ProofStep[][] = leaves.map((_, idx) => {
    const proof: ProofStep[] = [];
    let pos = idx;
    for (let d = 0; d < levels.length - 1; d++) {
      const lvl = levels[d];
      if (pos % 2 === 0) {
        proof.push({ side: "R", sibling: lvl[pos + 1] });
      } else {
        proof.push({ side: "L", sibling: lvl[pos - 1] });
      }
      pos = Math.floor(pos / 2);
    }
    return proof;
  });
  return { root, proofs };
}

export function verifyMerkleProof(leaf: Buffer, proof: ProofStep[], root: Buffer): boolean {
  const leafPrefix = Buffer.from("PQA-LEAF:", "utf-8");
  const nodePrefix = Buffer.from("PQA-NODE:", "utf-8");
  let cur = sha3_256(Buffer.concat([leafPrefix, leaf]));
  for (const step of proof) {
    cur =
      step.side === "R"
        ? sha3_256(Buffer.concat([nodePrefix, cur, step.sibling]))
        : sha3_256(Buffer.concat([nodePrefix, step.sibling, cur]));
  }
  return cur.equals(root);
}

export class PQGuard {
  public readonly rootBudgetCents: number;
  public readonly activeTokens = new Map<string, LinearCapabilityToken>();
  public readonly spentNonces = new Set<number>();
  public readonly revokedTokens = new Set<string>();
  public cumulativeSpentCents = 0;

  constructor(opts: {
    rootBudgetCents: number;
    rootExpiryEpoch: number;
    allowedTools: string[];
    rootTokenId?: string;
    allowClassicalOnly?: boolean;
  }) {
    if (opts.allowClassicalOnly) {
      throw new Error("PQA-05 policy violation: classical-only fallback is forbidden.");
    }
    if (opts.rootBudgetCents < 0) {
      throw new Error("rootBudgetCents must be non-negative.");
    }
    this.rootBudgetCents = opts.rootBudgetCents;
    const id = opts.rootTokenId ?? "root";
    this.activeTokens.set(id, {
      tokenId: id,
      remainingCents: opts.rootBudgetCents,
      expiryEpoch: opts.rootExpiryEpoch,
      allowedTools: new Set(opts.allowedTools),
      parentId: null,
    });
  }

  public poolSumCents(): number {
    let sum = 0;
    for (const t of this.activeTokens.values()) sum += t.remainingCents;
    return sum;
  }

  public conservationInvariantHolds(): boolean {
    for (const t of this.activeTokens.values()) {
      if (t.remainingCents < 0) return false;
    }
    return (
      this.poolSumCents() + this.cumulativeSpentCents <= this.rootBudgetCents &&
      this.cumulativeSpentCents <= this.rootBudgetCents
    );
  }

  public splitToken(opts: {
    parentId: string;
    childA: { tokenId: string; budgetCents: number; allowedTools: string[]; expiryEpoch: number };
    childB: { tokenId: string; budgetCents: number; allowedTools: string[]; expiryEpoch: number };
  }): void {
    const parent = this.activeTokens.get(opts.parentId);
    if (!parent) {
      throw new PQGuardDeniedError("TOKEN_INACTIVE", `Parent '${opts.parentId}' is inactive or consumed.`);
    }
    const { childA, childB } = opts;
    if (
      childA.tokenId === childB.tokenId ||
      this.activeTokens.has(childA.tokenId) ||
      this.activeTokens.has(childB.tokenId)
    ) {
      throw new PQGuardDeniedError("DUPLICATE_TOKEN", "Child token IDs must be distinct and unused.");
    }
    if (childA.budgetCents < 0 || childB.budgetCents < 0) {
      throw new PQGuardDeniedError("NEGATIVE_BUDGET", "Child budgets must be non-negative.");
    }
    if (childA.budgetCents + childB.budgetCents > parent.remainingCents) {
      throw new PQGuardDeniedError(
        "LINEAR_BUDGET_EXCEEDED",
        `Split ${childA.budgetCents + childB.budgetCents}c exceeds parent '${opts.parentId}' balance ${parent.remainingCents}c (AIS-10).`,
      );
    }
    for (const t of [...childA.allowedTools, ...childB.allowedTools]) {
      if (!parent.allowedTools.has(t)) {
        throw new PQGuardDeniedError("SCOPE_ESCALATION", `Tool '${t}' outside parent allowlist (PQA-02).`);
      }
    }
    if (childA.expiryEpoch > parent.expiryEpoch || childB.expiryEpoch > parent.expiryEpoch) {
      throw new PQGuardDeniedError("EXPIRY_ESCALATION", "Child expiry cannot exceed parent expiry (PQA-02).");
    }

    // Atomically consume parent and mint linear children
    this.activeTokens.delete(opts.parentId);
    this.activeTokens.set(childA.tokenId, {
      tokenId: childA.tokenId,
      remainingCents: childA.budgetCents,
      expiryEpoch: childA.expiryEpoch,
      allowedTools: new Set(childA.allowedTools),
      parentId: opts.parentId,
    });
    this.activeTokens.set(childB.tokenId, {
      tokenId: childB.tokenId,
      remainingCents: childB.budgetCents,
      expiryEpoch: childB.expiryEpoch,
      allowedTools: new Set(childB.allowedTools),
      parentId: opts.parentId,
    });
    if (!this.conservationInvariantHolds()) throw new Error("Conservation invariant violated");
  }

  public revokeToken(tokenId: string): number {
    const tok = this.activeTokens.get(tokenId);
    if (!tok) throw new PQGuardDeniedError("TOKEN_INACTIVE", `Token '${tokenId}' is not active.`);
    this.activeTokens.delete(tokenId);
    this.revokedTokens.add(tokenId);
    return tok.remainingCents;
  }

  public authorize(req: ToolAuthRequest, toolName: string, costCents = 0): AuthDecision {
    if (!(req.ed25519Valid && req.mldsa65Valid)) {
      return {
        allowed: false,
        code: "HYBRID_DOWNGRADE",
        reason: "Both Ed25519 and ML-DSA-65 signatures are required (PQA-05).",
        remainingCents: 0,
        globalSpentCents: this.cumulativeSpentCents,
      };
    }
    if (req.merkleRoot) {
      if (!req.merkleLeaf || !req.merkleProof || !verifyMerkleProof(req.merkleLeaf, req.merkleProof, req.merkleRoot)) {
        return {
          allowed: false,
          code: "MERKLE_INVALID",
          reason: "SHA3-256 Merkle inclusion proof failed (PQA-01).",
          remainingCents: 0,
          globalSpentCents: this.cumulativeSpentCents,
        };
      }
    }
    if (this.spentNonces.has(req.nonce)) {
      return {
        allowed: false,
        code: "REPLAY_NONCE",
        reason: `Nonce ${req.nonce} already consumed (PQA-04).`,
        remainingCents: 0,
        globalSpentCents: this.cumulativeSpentCents,
      };
    }
    const tok = this.activeTokens.get(req.tokenId);
    if (!tok) {
      return {
        allowed: false,
        code: "TOKEN_INACTIVE",
        reason: `Token '${req.tokenId}' inactive, consumed, or revoked.`,
        remainingCents: 0,
        globalSpentCents: this.cumulativeSpentCents,
      };
    }
    if (req.nowEpoch > tok.expiryEpoch) {
      return {
        allowed: false,
        code: "EXPIRED",
        reason: "Capability token expired (PQA-03).",
        remainingCents: tok.remainingCents,
        globalSpentCents: this.cumulativeSpentCents,
      };
    }
    if (!tok.allowedTools.has(toolName)) {
      return {
        allowed: false,
        code: "TOOL_DENIED",
        reason: `Tool '${toolName}' outside capability allowlist (PQA-03).`,
        remainingCents: tok.remainingCents,
        globalSpentCents: this.cumulativeSpentCents,
      };
    }
    if (costCents < 0 || costCents > tok.remainingCents) {
      return {
        allowed: false,
        code: "LINEAR_BUDGET_EXCEEDED",
        reason: `Cost ${costCents}c exceeds remaining ${tok.remainingCents}c (AIS-10).`,
        remainingCents: tok.remainingCents,
        globalSpentCents: this.cumulativeSpentCents,
      };
    }

    tok.remainingCents -= costCents;
    this.cumulativeSpentCents += costCents;
    this.spentNonces.add(req.nonce);
    return {
      allowed: true,
      code: "ALLOW",
      reason: "Authorized under PQ-Guard.",
      remainingCents: tok.remainingCents,
      globalSpentCents: this.cumulativeSpentCents,
    };
  }

  public wrapMcpTool<TArgs, TRes>(
    toolName: string,
    costFn: (args: TArgs) => number,
    handler: (args: TArgs) => Promise<TRes> | TRes,
  ): (auth: ToolAuthRequest, args: TArgs) => Promise<TRes> {
    return async (auth: ToolAuthRequest, args: TArgs): Promise<TRes> => {
      const cost = costFn(args);
      const decision = this.authorize(auth, toolName, cost);
      if (!decision.allowed) {
        throw new PQGuardDeniedError(decision.code, decision.reason);
      }
      return await handler(args);
    };
  }
}

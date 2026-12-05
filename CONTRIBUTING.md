# Contributing to `graviton-cert`

Thank you for your interest in contributing to `graviton-cert` (Graviton Research Foundation). We welcome bug reports, independent audits of existing proofs, new Lean 4 studies, and empirical confrontation tools.

## Verification Standard

Every pull request that adds or modifies Lean 4 proofs must satisfy the repository's strict zero-dependency kernel standard:

1. **Zero external Lean dependencies** beyond Lean 4's core library (`lean-toolchain`).
2. **Zero `sorryAx` and zero custom axioms** outside Lean's standard core (`propext`, `Classical.choice`, `Quot.sound`).
3. **Explicit epistemic boundaries**: every registered claim in a `StudyCertificate` must declare its `assumptionIds` and `doesNotEstablish` boundaries, and any unmeasured empirical or open theoretical requirements must be declared in `openGates`.
4. **Zero-dependency Python tools**: companion scripts under `tools/` should rely only on the Python 3 standard library.

## Running the Automated Test Suite

Before opening a pull request, run both the Lean 4 kernel audit and the Python test suite:

```bash
lake build
lake exe graviton-cert
python3 tests/run_tests.py
```

All commands must exit with status `0` and zero compiler warnings.

## Reporting Issues & Seeking Support

- **Bug reports & theorem challenges:** Open an issue at https://github.com/GravitonR/graviton-cert/issues with the exact theorem ID (e.g., `GM-13`, `ARR-04`, `QSC-03`) or tool command.
- **Security disclosures (PQC/agent tools):** Please report suspected security issues via GitHub Issues or by contacting the maintainer listed on https://gravitonresearch.org.
- **New study proposals:** Include a concise statement of the theorem(s), explicit assumptions, and what the formalization does *not* establish.

## Code of Conduct

All contributors and reviewers are expected to engage constructively, focus critique on technical and mathematical substance, and respect open scientific inquiry.

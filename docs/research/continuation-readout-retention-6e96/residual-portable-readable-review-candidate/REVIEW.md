# Residual portable-run readable verifier specialization

**Source/static metadata revision. Independent delta review pending. No actual portable admission, fresh receipt, audit result or proof acceptance is inferred.**

This specializes the reviewed residual wrapper with SHA256 `b6585c0a33c6300216f1a754d928a09c2d865d9aa2898bfc7d665d4219b425dd` for actual [run 48545012182, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48545012182).

Exactly six identity/pin literals change:

| Field | Original | Revised |
|---|---|---|
| Producer commit | `3571ea2d62fa0b1fb2a0f9850890101c785cc851` | `eecf37fa07d6aae7489bfe2a2cd9237cc741f62c` |
| Workflow SHA256 | `f3a3364103111793a0fa116e537fc399a6feb4a285a7fd91a2d80f93ee93ba2c` | `61ef3c3f1779e46863cce19ee97d2e60d89035b011d17bda3a116610e780c8d6` |
| Run ID | `48524213011` | `48545012182` |
| Residual-bound source SHA256 | `34e4a9478a728c04354b123b8cdf80eebd41cc19627e949a0be40c52c428ae4e` | `28543e7d943377a45b724f55a79eddfca549304b4055f72e95e3c82b469303bb` |
| Proof source commit | `2a7ff96c61da7a23836c93b6dba507154f5fedbf` | `2321bd20c5d10aebd82d392cdb5025e122598e4d` |
| Exact plan/comparison base | `823065e09d10b0251c770b0f399ce9424fd15f50` | `2a7ff96c61da7a23836c93b6dba507154f5fedbf` |

The sixth change is required by the actual workflow: it plans repaired consumer 2321 against its direct parent 2a7. Root and the independent reviewer explicitly agreed to this identity-only update. The equality check itself is not relaxed.

Reversing these six exact replacements recovers every original wrapper byte. No verification logic, condition structure, source scope, path rule, inherited-output rule, fresh owned-root exclusion, receipt relation or audit invocation changes. The unchanged source pins are the general residual-calculus owner and audit `76ca01da57db2f814cf4115df6df80b5995d517cabcb8e9c368b038ddf05c038`. The contribution manifest, seven controls, compiler/ABI and all other pins remain unchanged.

The adjacent audit-record parser is an exact unchanged copy with SHA256 `d23ed60d7f0ca02d5b6d852864486f33f78fc869b0e415938dff23b0dc179d25`; its historical filename is preserved so the wrapper's default parser path does not change.

The immutable workflow was independently fetched at orchestration commit eecf37 and matched SHA61ef. Actual run API 48545012182/1 identified that same producer, expected branch/path and push event; it was queued when inspected. The repaired consumer commit is a direct child of 2a7. Its public comparison modifies only the expected residual-bound Lean module plus documentation; the original other owners, audit, manifest and common controls are unchanged. The published owner bytes independently match SHA28543.

Specialized wrapper SHA256: `c23fb287b686e6fa3b0e5a88d12df20015ed8f4bcaea524bd2987f646079b4e2` (14853 UTF-8 bytes). Only source-delta and Python syntax checks are performed here. The original binary-rehash/replay disclaimer and separate mathematical-contract-review requirement remain unchanged.

The compact `PACK-LATEST-CHECK.md` records why older b3 run records are not expected to be re-exported by either immediate portable donor. It does not substitute for actual archive/marker validation.

No controller activation, compiler execution, cache mutation, workflow change or actual evidence acceptance occurs in this revision.

# Independent projection-repair addendum — 6 December 2026

**Verdict: SOURCE REVIEW PASS. The complete six-root acceptance remains pending.**

This addendum records a second concrete elaboration repair. It supplements the original mathematical reviews and the earlier selection-binder notation addendum without replacing their historical evidence. The repair preserves the mathematics and keeps quotation prechecking enabled.

## Actual run evidence

GitHub run `47661730222` used helper head `a8623d9eeff4bb5ce5a6ba116f9b56168ac82ba0`, runtime merge `bf7ec9bfef97521fe4fe6f996b1c5b679e8e7765`, and proof source `5178365d794227a56fdb22f372ff243a51d2a03e`. The provider marked the overall run as a failure. Its artifact is `15992863360`, archive SHA256 `80c376eb7edc3d6764a837dd51d68a63a23a0f0f74bb31019769e3b6e1afc4bc`.

I independently verified the provider/archive binding and every one of the 4,801 manifested files, including their sizes and hashes. The manifest correctly records `candidate_complete=false`.

The actual receipts record these successful invocations:

| Module | Seconds | Strict warnings | Stable inputs | Exported output parts independently rehashed |
|---|---:|---|---|---:|
| `NativeCylindricalProfileMass` | 20.023 | Yes | Yes | 6 |
| `NativeCylindricalProfileMassWeights` | 18.813 | Yes | Yes | 6 |
| `NativeCylindricalProfileMassAudit` | 6.024 | Yes | Yes | 6 |

All three receipts bind to this same provider run, the exact recorded source hashes, Lean 4.36.0, the pinned compiler digest, and the explicit 10000 MiB cap. I rehashed all eighteen exported output parts against their receipts. The original audit transcript passes the unchanged independent parser: 105 declarations, 85 private declarations, two actual implementation origins, all six required public theorem heads, and only `propext`, `Classical.choice`, and `Quot.sound` recursively.

These are observed partial-run results. This addendum does not replace the complete recursive dependency review or the final successful-run acceptor, and it does not waive fresh checking of these three roots in the final candidate.

The next module, `NativeCylindricalProfileMassUnconditional`, failed after 14.408 seconds with stable inputs, strict warnings, the same 10000 MiB cap, and no output artifacts. Its failed receipt SHA256 is `52c41327cbc3eacae52f9a408254a2f37a6ee836dd5c391c9bbe63b12bed5e92`; the log SHA256 is `48b50d540f2d195b11ef90d25b61674e9219778794bcda3450147151eee79672`.

The log contains four initial quotation-precheck failures for `Lean.Parser.Term.proj`, at the local notation definitions for outgoing/incoming `L₀` and `hprofile`. The remaining twenty-four errors are downstream missing elaborators for those failed notation definitions. The selected-member module has the same two incoming definitions but was not yet reached; its repair is proactive rather than an observed compiler failure.

## Exact source repair

Exactly six local notation definitions change: four in `NativeCylindricalProfileMassUnconditional` and two in `NativeCylindricalProfileMassSelected`. They replace the parenthesized-field syntax with explicit functions:

| Previous notation body | Explicit function application |
|---|---|
| `(WB).outgoingProfile` | `NativeCylindricalTestWindow.outgoingProfile WB` |
| `(WB).incomingProfile` | `NativeCylindricalTestWindow.incomingProfile WB` |
| `(WB).H` | `NativeCylindricalTestWindow.H WB` |
| `(WB).C` | `NativeCylindricalTestWindow.C WB` |

Each occurrence keeps the same `WB`: the original buffered `W` in the unconditional wrapper and the original buffered `T` in the selected assembly. The outgoing profile centre remains `C + 1`; the incoming centre remains `-(C) - 2`, with the negation explicitly parenthesized. The lower brane, original profile, height, stage, member, full chords, and all parameters are identical.

I compared the actual files with proof commit `5178365d794227a56fdb22f372ff243a51d2a03e`. Applying only the six specified notation replacements reproduces the new files byte-for-byte. Every theorem statement, proof body, selection binder type, and option line is otherwise unchanged. The same strict subsequence, same retained chain, its `2π` budget, the same-chain index contradiction, and the single original selector call are preserved.

No `quotPrecheck` option is added or disabled. No theorem, axiom, extra premise, relaxed audit, or proof bypass is introduced. I inspected every local notation definition in all six owned files and found no remaining occurrence of this concrete parenthesized-alias projection syntax. The core, weights, original audit, and supplemental audit files are unchanged.

## Frozen bindings and history

| Source | Previous SHA256 | Repaired SHA256 |
|---|---|---|
| `NativeCylindricalProfileMassUnconditional.lean` | `20636c1f7e75a4bf751de07bacbc92bd49149438c8a4ee4ce1384c28968b8ddb` | `1789922da0932879c50f8c19a871bc6b47839e969666648e93f51a55e542b130` |
| `NativeCylindricalProfileMassSelected.lean` | `98ddb7b1e0c48db55eba88a19af193bf4a7fce130b3211e803d924f9ae4682c0` | `c4647448f1e35945e043bd3e72c7ee6707b2425fdddca7f0f176862f82a060b9` |

The exact patch is `profile-mass-projection-repair.patch`, SHA256 `5f166d55083cf2701db84daed7b14be2d418499a11d3bf7973f478a17e92b6b7`.

The preceding six-source mapping remains preserved byte-for-byte as `profile-mass-referee-all-sources-before-projection-repair-5178365d.json`, SHA256 `5ff04d5718cb153812c9f4e64c9e718c087db23551fb12f25a1a12059b46e017`. The still-earlier source mappings and reports are also unchanged.

The active `profile-mass-referee-all-sources.json` and the versioned `profile-mass-referee-all-sources-after-projection-repair-20261206.json` now bind the six current source files, SHA256 `b942450b68ffcc08476b606d1a2bc4f67cf7679742fed436f8947f9d214e3ba1`. The accompanying machine-readable addendum is `profile-mass-projection-repair-referee-20261206.json`, SHA256 `3f56a4f1335cfa01a73c884c14ff55a527917db3fd2302945be11da1bb216c2c`.

## Remaining acceptance requirement

The next immutable candidate must contain these exact source bytes and recompute the required source certificates. All six owned roots remain forced fresh under the unchanged strict recipe. Final acceptance still requires both actual-origin audits, all seventeen public heads over four implementation origins, every owned output part, and the independent successful-artifact acceptance checks. The failed overall run is not a completed formalization acceptance.

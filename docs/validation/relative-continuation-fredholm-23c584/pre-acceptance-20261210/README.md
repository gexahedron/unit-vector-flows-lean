# Parameter-Fredholm diagnostic and source-review checkpoint

This packet is **not theorem acceptance**. The original action `continuation-analysis--parameter-fredholm` remains Open and PR #256 remains draft.

## Source and mathematical boundary

The complete nine-case source construction is at `78dfa66c2bf91e9db112424c25dafc7cb39e5c79`. Compiler repairs were independently reviewed and consolidated at `3353ebfc0bb3c79ec94b61ed2a58284035f23354`. They preserve the original mathematical contracts, coefficients, weight and joint section witness.

Integration candidate `337d92aa9457aa3a2ab0fe539ae61d8f39ecfc80` has parents `3353ebfc0bb3c79ec94b61ed2a58284035f23354` and current main `188fe6093c418124f56034e20da6e59f71b024e6`. Relative to that main commit it adds exactly 44 new files: 38 Lean implementation/audit roots, one contribution manifest and five explanatory/provenance files. No existing main file is changed.

The identity-face merge on main introduces an additional integration requirement. The existing joint Fredholm/native-section producer still projects to the unchanged `RetainedMovingNativeSectionAt` predicate. It does not by itself prove Fredholmness of the independently selected `retainedMovingSection_at_regularMember` packet. The integration must retain Fredholmness and identity onto in the same `NativeSectionChosen` before the full action is accepted. A clean Git merge and an unchanged existential predicate do not discharge that requirement.

Coordination and review: [claim #249](https://github.com/gexahedron/unit-vector-flows-lean/issues/249), [section owner #170](https://github.com/gexahedron/unit-vector-flows-lean/issues/170), [identity integration #205](https://github.com/gexahedron/unit-vector-flows-lean/pull/205). No manuscript mismatch is established by this packet.

## Exact-scope validation plan

[Run 48557256208](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48557256208), attempt 1, job 149189729371, uses validation commit `591bed0c07797b6c55d79e1bf1d9e8f533b12568`, whose proof parent is exactly `78dfa66c2bf91e9db112424c25dafc7cb39e5c79`.

The independently verified initial plan has 33 implementation roots and five exhaustive actual-origin audits; the explicit manifest is used without an inferred base. Whole-project mode is false. All 45 owned-source, manifest, compiler-configuration and controller body identities were independently checked by Git blob SHA-1 and SHA-256. The unchanged controller runs the contribution with `--fresh`.

`current-plan.json` and `current-source-identity.json` are the original bytes from artifact 16409574233. The ZIP is 5,921 bytes with SHA-256 `d5aef34955bdde9f52de60e0dee1be0cbd6dc9b03a0011483927cf3757c4d3f2`. The independent initial-plan review includes each inner-file digest. This establishes scope and source identity, not successful compilation or acceptance of any subsequent repair.

## Authenticated failed predecessor

[Run 48524570322](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48524570322), attempt 1, job 149075791425, failed. Its actual compiled merge was `f6cc5fb1a271f7f5d1be399346bfc76df1bcfd96`; its actual scoped plan had 29 roots and three audits. It did select the parameter-Fredholm action. The failure must not be described as a missing-action plan failure.

The preserved predecessor plan, summary, binding and error excerpt are original bytes extracted by the reviewed hosted reader from authenticated artifact 16404085489. The standard unchanged checkpoint restore verified all 85,628 file bodies. The complete checkpoint retains all original logs; the bounded error excerpt is not a replacement for them.

Checkpoint ZIP SHA-256: `a483c37d88d60e50821370e56309f6842d9f12c8bf019c3a1ccd4848296eae7e`.
Inner checkpoint SHA-256: `0f7568a4418628e358829632a69c3ea540d2495fd84650485cfd29e1d0fe6f73`.
Bounded reader artifact 16411012958 ZIP SHA-256: `619a941076446326f76b5c6a143233f23625d096adaa454c95ded3d327f416f9`.

The RawSection failures were warnings omitted by the original error-only excerpt. Read-only helper run 48560702523, job 149201940804, at reviewed workflow commit `44bd098302e025671c56d63d109ddae597aef624`, streamed and hashed the entire original job log and extracted those warnings into artifact 16411438013. The full log was 26,292,275 bytes with SHA-256 `76a60fab4d97568c564dfe521f1df9721a5262049d2252bc02a312df70bdc928`. The original bounded diagnostic JSON is included.

## Acceptance still required

The repaired integration and any shared-selection strengthening need their own exact-source fresh build, complete origin audits including private/generated declarations, the standard axiom boundary, and independent contract/evidence review. No failed-run cache progress, source review, initial plan, provider status or diagnostic helper substitutes for these checks.

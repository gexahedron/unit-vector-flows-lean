# Independent review: original state-coefficient audit and retained-state indices

## Decision and scope

**PASS, source design and exact delta only.** This review binds the three-owner audit/parser/manifest at `0052afd0224d6185945f915d347760e5c2e06498` and the retained-state binder/index revision at `891cff93874514ec21f97641eece1e971166c43f`. It does not assert Lean elaboration, fresh-root acceptance, actual generated declaration counts, or an independent binary replay. The full continuation breaking/sliced-inverse action remains Open.

The three-owner mathematical review belongs to the separately preserved witness review. This independent review checks the exact retained-state telescope clarification, the four named public contracts, the source-bound checker specialization, and the contribution manifest. The proposed two generic `le_max_right 0 BG/BF` annotations are outside this frozen delta and must retain their own exact source binding.

## Immutable inputs

All paths below are relative to `docs/research/continuation-readout-retention-6e96/`.

| Item | Immutable location | Bytes | SHA-256 |
|---|---|---:|---|
| New retained source | `891cff93:state-coefficient-candidate/JainFirst/Pairwise/NativeRetainedContinuationStateCoefficient.lean` | 6,854 | `14f252c5f04bb416c23784ea48166d57eb7f057232a4bca7c23c00378ae84e8e` |
| Original retained source | `29583963:state-coefficient-candidate/JainFirst/Pairwise/NativeRetainedContinuationStateCoefficient.lean` | 6,129 | `63a50635110f4205435eac7e6ff220dec45a370cb14ec0a14005746aed308b35` |
| Exact retained diff | `891cff93:state-coefficient-independent-review-candidate/retained-state-explicit-indices.diff` | 2,116 | `9db1e59f3cb4dde9771970c7b735abbc47726fa2e66396d23091dcbd3c33225e` |
| Audit | `0052afd0:state-coefficient-audit-candidate/JainFirst/Pairwise/NativeStateCoefficientAudit.lean` | 22,627 | `1ccd6bb55a12edcc16bc844fc82ce4b35448a16f756e1c27a7d4cf148d3cb6eb` |
| Record parser | `0052afd0:state-coefficient-audit-candidate/verify_original_state_coefficient_audit_records.py` | 16,020 | `5a0f2c4bb0f49d767f0f2526ff39ab4ea240cb9080d11cb546612b8b57a5e023` |
| Contribution manifest | `0052afd0:state-coefficient-audit-candidate/ci/lean/contributions/continuation-original-state-coefficient-20261210-6e96.json` | 337 | `2402f953730a5406d993f658bb53ad6a1f78b4837535756bfe0dba01266d8ed1` |

The new retained source's Git blob is `4ac49186c7e67ccd0b447eab1f2e047e3487d346`; the audit, parser, and manifest blobs are respectively `f3b0dd8ee0a98fd2caf65cd91c8c71f021257af4`, `2e5303961872fd573efbb7d1609b4e667d8eeb0b`, and `4c23988605e85fa731c55e3448667432cf67d4b5`.

The other source inventories were checked against the original generic owner `b16668d1f1391df5200addc88bce1865f19ca3bb0c2a0c098c16b4e43277f8df` and the preglue-centre owner `1d016ea0cfa1918ccfc1963231cdc807eaad0ed5fa5936f0c7a7c4bcc3fe4066`. This inventory check is not acceptance of a later source revision.

## Retained-state delta

I read the complete new retained-state source and the complete original-to-new diff. Reversing precisely the two declaration-local binder changes and two explicit `RetainedReadoutAt` applications reconstructs every original source byte.

The ambient `C` and dependent `x` binders are removed from the section-level variable command. Each of the two theorems now binds its own original `C : Chart` and `x : StripW1p δ C.planes 4` before its readout certificate. The certificate application names exactly the existing `E, A, X, H, M, I, form, D₀, Pminus, Pplus, O, K, family, δ, lower, upper, lowerBrane, upperBrane, input, output` indices and then the original `incl, C, x`.

These are the same original indices of the accepted geometry package's `RetainedReadoutAt`; the actual geometry contracts were independently checked in the accepted `eef58a64` fresh audit and the review at `cd072d396895d8356250f291f27ba335ea850414`. There is no new certificate, state, weight, boundary plane, family, or radius.

Both theorem conclusions and proof bodies, as well as imports, options and local instances, remain byte-identical. This is an explicit intended-telescope clarification, **not textual theorem-header identity and not a reproduced compiler diagnostic**. The next fresh compiler and full-contract audit must still establish the actual elaborated types and warning-free owned roots.

## Exact public inventory

| Owner | Required theorem contracts |
|---|---|
| `JainFirst.Analysis.SpatialCoefficientFirstJetLp` | `JainFirst.Analysis.exists_spatialCoefficientFirstJet_lp` |
| `JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient` | `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.coordinate_firstJet_bound`; `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.exists_stateCoefficient` |
| `JainFirst.Pairwise.NativeFramedSectionCentreCoefficient` | `JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.exists_centreCoefficient` |

The source-written inventory has three owners and four public theorem contracts. It has no explicit private helper, definition-body, structure, constructor, or direct-projection contract. Local instances and generated declarations remain covered by the exhaustive actual-origin traversal; no predicted generated count is substituted for actual environment data.

Each owner has both an exact public import and an exact import-all. The audit's count/kind checks and the parser's inventory agree on all four full names and owner assignments. I independently matched the declaration headers to the three frozen sources.

## Checker and parser preservation

The audit baseline is the already reviewed all-stage audit at `8339003e364535f99050e75b0fa8fc995cd274c2`, Git blob `cd6d13660f1f68e2ea28442a1becd2177484bab0`, 22,987 bytes, SHA-256 `65340f7a17d079cdd670428dff7cab61a48963dd43f8d9a3a4b56dfada1d0fa4`.

From `let kindOf` through end of file, the entire new audit is byte-identical after exactly these descriptive substitutions:

| Baseline text | New text | Occurrences |
|---|---|---:|
| `original-ordinary-allstages` | `original-state-coefficient` | 16 |
| `Original-ordinary-allstages` | `Original-state-coefficient` | 32 |
| `ORIGINAL_ORDINARY_ALLSTAGES` | `ORIGINAL_STATE_COEFFICIENT` | 6 |
| `the one-owner original ordinary all-stage directional audit` | `the three-owner original state coefficient audit` | 1 |

Thus actual-module ownership, closed/full rendering, exact declaration kinds, public visibility, private-name resolution, exhaustive generated declaration traversal, recursive axiom collection, unsafe/partial/open rejection, stored-body checking, origin accounting and total reconciliation are unchanged. The direct-import diagnostic changes its description; its rejection condition is identical.

The baseline parser is SHA-256 `050c37ebe6e348d0432b90638e7a40fe82def51a912b8d76f14a33f73699c59e`, Git blob `a757458659b47953d301659ef785a84c1337f0dc`. The helpers from `def require` to `def inventory` and the whole `def verify` through end of file are byte-identical. Only source pins, record-prefix description, and the explicit three-owner/four-theorem inventory specialize the parser.

I independently rehashed the native immutable audit/parser, parsed the Python AST, extracted the inventory, and exercised two negative cases. An empty log rejects for absent required public/private contracts; a changed audit source rejects against the pinned source hash. No real Lean log was supplied and no compiler was run.

## Manifest and next gate

The manifest uses the required singular `action` string `continuation-maps--breaking-sliced-inverse`, exactly the three implementation roots above, and exactly `JainFirst.Pairwise.NativeStateCoefficientAudit` as its audit. It contains no stale plural `actions` key, unrelated root, or previous audit.

This source-design PASS permits preparation of a separately bound four-root hosted gate. Acceptance still requires the exact eventual implementation bytes, original run/attempt/controller and artifact identities, all four fresh roots, this exhaustive audit and parser, and independent reading of the actual four full theorem contracts. In particular, the retained-state application must still retain the original state and parameter, and the coefficient must remain the full four-term raw symbol rather than an assumed bounded coefficient or an altered state space.

# Full originating-declaration audit review

**Decision:** the successful diagnostic transcript agrees with the exact source inventory and supports the stated analytic and fixed-datum native index reduction. The original action `continuation-maps--breaking-recovered-index-one` remains **Open**. The final fresh common strict run passed all 20 owned roots, and its actual transcript and source/output records have been rebound below.

## Reviewer role

This review was performed by `/root/ownership_audit`, the author of Slice, Estimate, Perturbation, RightInverse, CoordinateJetsBound, CoordinateJets and the three audit modules. It is an author transcript-consistency review, with cross-component inspection of the other implementations. It does not claim independent acceptance of its author’s code. The analytic review by build_setup, focused actual-type review by paper_audit and root review provide separate scrutiny.

## Exact evidence

- Reviewed source freeze: `acebf497e0c0b448596740d74eec7d48cf442302`.
- Diagnostic run: `1796826756026588682`; compiler exit code `0`; warnings treated as errors.
- FullAudit source SHA-256: `b3ea4970e5ee3a8a9df8a4827650d343c45aaeb7328121f73dc162f289bc0230`.
- Complete transcript SHA-256: `f7777ca05c9472303c0e56fb7c35eb4345d42a8ba2f077ca3924ac8e0f925108`.
- Receipt SHA-256: `a140173cfa34297a39fc84c0d6999a1846acdf17d393c145d76c83d87b878d86`.
- Compiler SHA-256: `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.

The exact observed log and receipt paths, invocation, per-source hashes and complete declaration inventory are recorded in [audit-review.json](audit-review.json). All 140 recorded diagnostic input files were rehashed; each matched the before/after receipt. All six compiler output facets also matched. The 17 implementation source hashes and FullAudit source hash are direct inputs of this run. The two auxiliary audits are separately source-bound and are not represented as imports of FullAudit.

This initial evidence was the qualified-profile diagnostic invocation at 3000 MiB. The final acceptance binding uses the separate fresh common `ci.py _strict` run described next.

## Fresh common strict replay

The accepted run is `strict-acebf497-20261209-m4000`, at the same frozen source commit, using one worker and 4000 MiB. Its summary reports exit code zero; all 20 owned roots passed with stable inputs. The individual records and plan match every reviewed source hash. The actual real compiler hashes, all 20 logs and all 120 owned compiler output facets were rehashed and matched their records.

The final FullAudit imports all 102 facets of the 17 freshly compiled implementation modules plus 12 toolchain facets. All 114 imported facets were independently rehashed and matched. Its 383,586-byte stdout is **byte-for-byte identical** to the previously reviewed diagnostic transcript: the same SHA-256, all 96 public rows, all nine definition bodies, all 217 originating rows, all 17 origin summaries and the total record. Thus the semantic review is bound to the actual final run, without treating an earlier diagnostic as a fresh build.

The initial common attempt at 3000 MiB is retained separately and rejected: 11 roots passed, three failed with memory errors, and six were blocked. No source or gate change separated the attempts. Its failed status is preserved in the JSON record and is not included in the successful build count.

Only the 20 owned roots are described as freshly rebuilt. Qualified borrowed dependencies were reused. The independent execution, gate, cache and archive review by paper_audit complements this transcript review; this report does not claim that every transitive dependency was rebuilt.

## Inventory and recursive axioms

| Check | Observed result |
| --- | ---: |
| Implementation origins | 17 |
| Actual originating declarations | 217 |
| Private declarations included | 45 |
| Exported declarations | 172 |
| Required public heads | 96 |
| Required theorem / definition / inductive / constructor heads | 83 / 11 / 1 / 1 |
| Contract definition bodies printed and reviewed | 9 |

All 96 required rows match the audit’s static name, owner and kind inventory. They also match the exhaustive originating rows in their full rendered types and Lean expression fingerprints. The 95 explicitly declared source API heads are all covered; the additional required head is `RecenteredFixedCoefficients.mk`, included to expose the precise constructor premises. The summary emits separate theorem, definition and inductive counts but no constructor count, so its three subtotals add to 95 while the correct required-public total is 96.

Every actual-origin constant is included by Lean’s originating-module metadata, including private and compiler-generated declarations. Per-origin counts and visibility flags reproduce the total. Full types have no omission marker. All recursive axiom sets are subsets of `propext`, `Classical.choice`, and `Quot.sound`; their union is exactly those three. There are no actual-origin axiom or opaque declarations. The nine contract bodies have complete rendered terms and agree with their intended public definitions.

## What the actual compiled statements establish

The slice argument uses the original phase covector to identify the full derivative’s kernel with the real line. Together with surjectivity this proves Fredholm index one. The perturbation argument derives the derivative defect from the quadratic remainder, with bound `2 * C * ‖x‖`, and preserves the same codimension-one slice when the stated Neumann bound is less than one.

The original-right-inverse consumers quantify over the supplied full-source operator `Q`, require its right-inverse equation and exact range equal to the phase kernel, and retain its original norm bound. The rendered equivalence body uses the literal codomain restriction of `Q`; its included inverse is exactly `Q`, with equal operator norm. The family conclusion retains the supplied frames, phase, correction, original weight and recovered map while increasing the common neck threshold.

The coordinate first-jet bound is proved from compact injective readout geometry and the actual native end jets. The coefficient constructor does not assume an external correction derivative bound. Its background contains the actual correction value and derivative. The rendered shifted zeroth coefficient includes both correction derivative terms, and the native section and linearization definitions use the actual recentered and shrunk tube with these shifted coefficients.

The theorem `RecenteredFixedCoefficients.stateLinearization_eq_original_derivative` identifies this actual fixed-datum native linearization with `fderiv ℝ S.sectionMap b`. This equality is proved from local section agreement and is not a field assumed by the coefficient constructor. The final fixed and family consumers consequently prove Fredholm index one for that operator at the literal recovered map. The hypotheses that supply a coherent inverse/correction family and genuine native recoveries/end jets remain explicit upstream prerequisites.

## Remaining original-contract obligation

The original action explicitly asks for the index of `RetainedNativeChart.stateLinearization` in the original retained continuation atlas. The present conclusion is the state linearization of `RecenteredFixedCoefficients`, a concrete fixed-`K` spatial realization. It does not yet attach that realization to the original Hilbert-parameter atlas or its full native zero-neighborhood, and it does not prove a separate coordinate/index comparison achieving the same identification.

That missing attachment is part of the action’s original statement. Surjectivity transfer or a narrower fixed-datum chart implication cannot close it. The milestones and atomic catalogue records were independently parsed, agree exactly, and both remain Open. Their full original record and a canonical hash are preserved in the JSON review. No manuscript correction is justified by this remaining implementation gap.

The complementary [actual-type review](actual-type-review.md) records the focused semantic inspection of the printed final statements and all nine bodies. The actual final strict transcript, per-root records and output facets have now been rechecked and bound to this review. Root acceptance and the separate execution/artifact review remain distinct from this author consistency review.

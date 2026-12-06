# Selective reuse of PaperLib

Google DeepMind's [formal-papers / PaperLib](https://github.com/google-deepmind/formal-papers/tree/642cfe616ff9cac7357068d0bb3f4043ef4a7be6) has useful proof components for this project. The integrations reuse exact triple-chart transition laws and two-sided Newton residual estimates. They apply to the existing quotient coordinates and to the same retained native correction data. A systematic comparison covers all 108 remaining actions in the recorded blueprint snapshot. Supporting estimates do not close the native collar, coverage, compactification or final graph-theorem obligations.

## Follow-up from the external candidate audit

The [6 December follow-up](formal-papers-reuse/followup-20261206.md) corrects the earlier search omissions and adds three useful supporting steps: Fredholm/index attachment for the literal finite Hamiltonian derivative, a quantified inverse on the native disc-node constraint with its neck-splice application, and original continuation-energy convergence on compact interior regions for the same retained chart limit. These reuse the already pinned TauCeti/native APIs; the Schur and analytic PaperLib suggestions exposed the missing attachments. General Lyapunov–Schmidt reduction is genuinely broader, but the selected regular-family route already has the necessary parameter-preserving universal charts. The follow-up gives exact consumer and hypothesis comparisons, including Sard and both Maslov APIs. Supporting steps are accepted for proof savings without claiming that they close a whole action.

## Implemented and checked

### Quotient-chart transitions

- [TransitionCocycle.lean](../../JainFirst/Imports/PaperLib/TransitionCocycle.lean) contains eight selectively adapted theorems with a Mathlib-only dependency.
- [RegularQuotientTransitionCocycle.lean](../../JainFirst/Analysis/RegularQuotientTransitionCocycle.lean) supplies four theorems for the existing quotient-coordinate records, allowing different completed spaces, derivatives, kernels, centres and representation relations over the same quotient carrier.
- [RegularQuotientTransitionCocycleAudit.lean](../../JainFirst/Analysis/RegularQuotientTransitionCocycleAudit.lean) checks every declaration originating in both modules, requires all twelve public theorem heads, and rejects recursive axioms outside `propext`, `Classical.choice` and `Quot.sound`. It also proves a counterexample to cancellation without the middle-chart restriction.

For the same supplied charts `S`, `T`, `U`, the exact composed-transition domain is

```lean
((S.chart.symm.trans T.chart).trans (T.chart.symm.trans U.chart)).source =
  (S.chart.symm.trans U.chart).source ∩ S.chart.symm ⁻¹' T.chart.source
```

`transition_cocycle` proves source equivalence to the appropriately restricted direct transition. `transition_cocycle_of_overlap` removes the restriction given `S.chart.source ∩ U.chart.source ⊆ T.chart.source`. `transition_representatives` proves that the two already selected readouts represent the same original quotient point. No new representative or geometric datum is selected.

Use the adapter by importing `JainFirst.Analysis.RegularQuotientTransitionCocycle`. This is a local chart identity: smooth transition maps, collar construction, global coverage and geometric overlap compatibility remain separate inputs. In particular it does not discharge `collar-coverage--collar-coherence`.

All five targeted strict builds passed. The [verification receipt](formal-papers-reuse.json) binds the source hashes, build receipts and recursive axiom inventory. The [independent review](formal-papers-reuse/referee.md) accepts the mathematical scope and domain restrictions. Builds cover the three new sources and two unchanged prerequisite modules; this is a scoped check, not a fresh whole-project compilation. The initial transition contribution changed no blueprint records, positions, generated blueprint views, manuscript, dependency pins or frozen umbrella imports.

The concurrently landed [NativeSelectedStageObservedCocycle.lean](../../JainFirst/Pairwise/NativeSelectedStageObservedCocycle.lean) applies the imported source identity to actual observed strip charts, combining it with their existing smooth-overlap theorem. It preserves the same weight and full chords and proves smooth composition and equality on the exact triple overlap. This contribution arrived in `3b2dd8d`; it is source-reviewed in the campaign and is outside the new Newton build scope.

### Residual estimates for the retained corrections

[NewtonResidual.lean](../../JainFirst/Imports/PaperLib/NewtonResidual.lean) extracts the two-sided estimate from [`ImplicitFunction.exists_unique_zero_newton_contraction`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Analysis/Calculus/PointwiseImplicit.lean#L138). It adapts the proof to the existing Picard map and a right inverse `Q` of `D`. For the **supplied** zero `x` and a trial point `y` in the same inverse slice and Newton ball,

```text
(2/3) · ‖Q (f y)‖ ≤ ‖x - y‖ ≤ 2 · ‖Q (f y)‖.
```

[NativeRestoredStageResidualStability.lean](../../JainFirst/Pairwise/NativeRestoredStageResidualStability.lean) provides three concrete native applications:

- `RestoredStageCorrectionData.residual_stability` bounds distance to the record's original correction using its own inverse and restored residual.
- `tendsto_retainedTrial_sub_correction_of_residual` turns vanishing trial residuals into convergence to those same corrections in their original source norms, even when the completed spaces depend on neck length.
- `eventually_retainedTrial_physical_displacement_of_residual` combines this with existing correction decay and physical displacement control on the whole closed strip.

Import `JainFirst.Pairwise.NativeRestoredStageResidualStability` for the native API. Supply the actual `RemainderEstimateAt` on the same restored equation, `r ≤ ρ`, `K ≥ 0`, and `4*M*K*r ≤ 1`. These are explicit inputs, not fields of `RestoredStageCorrectionData`; enlarging a record's bounds with `withBounds` does not automatically preserve them. Trial points must lie in the same inverse range and ball. The result requires no global source isomorphism, inverse-family continuity or new selection of corrected solutions. It supplies the quantitative comparison step for uniqueness/coverage work; obtaining trial coordinates for every nearby native solution, quotient reparametrization, higher jets, full building convergence and collars remain separate.

Five scoped strict builds pass: the three new sources and two unchanged direct prerequisites. [NativeRestoredStageResidualStabilityAudit.lean](../../JainFirst/Pairwise/NativeRestoredStageResidualStabilityAudit.lean) checks all eight declarations of the two implementation origins, including three private declarations, and guards the four exported theorem heads. Every recursive axiom is one of `propext`, `Classical.choice`, `Quot.sound`. It also proves that the upper bound fails off the slice, even for projection from `ℝ²` to `ℝ`. The [campaign receipt](formal-papers-campaign.json), [strict output](formal-papers-reuse/newton-strict-audit.txt) and [independent review](formal-papers-reuse/campaign-referee.md) record the exact scope. This is not a fresh compilation of every transitive dependency.

## Complete remaining-action comparison

The [108-action matrix](formal-papers-reuse/frontier-matrix.json) records the exact native consumer, candidate declaration, reuse decision, remaining hypotheses and evidence for each Open or Conditional action in the captured blueprint. The [frontier report](formal-papers-reuse/frontier-report.md) explains the decisions. This is a targeted consumer audit of the full remaining frontier, not a claim that every one of PaperLib's 84,018 modules has been individually reviewed.

| Area | Reuse decision | What remains to construct |
| --- | --- | --- |
| Triple-chart coherence | Keep the small port and the existing regular-coordinate and native observed-chart applications. | Realize each geometric collar on the actual native charts; chart algebra alone does not give a collar. |
| Newton comparison | Use the new same-slice residual estimate and native applications above. General existence/parameter continuity already come from `StrongParametricNewton`. | Coordinates for arbitrary nearby native solutions, moving-source identifications, and genuine quotient coverage. |
| Disc necks and concentration | Reuse the already pinned TauCeti annular estimates, Jain `BubbleHalfAnnulusEnergy`, and the actual chart-confinement/extraction APIs. Additional PaperLib full-annulus ports would duplicate weaker interfaces. | The marked disc preglue, boundary-preserving source plumbing, original weighted residual and inverse estimates, and smoothing class identity. |
| Gauge and Fredholm comparisons | Reuse local dense-core transfer, the existing base Hamiltonian transport, `VariablePrincipalFredholm`, and TauCeti `index_coprod`. | The same actual continuation section, boundary fields, end frames, coefficients and admissible variations. A generic gauge or index formula does not attach these. |
| Collars, compactification and parity | Reuse `CollarGluing`, `CollarAssembly`, actual native quotient/overlap APIs and existing boundary parity. | Same-map injectivity, complete face coverage, original energy/class conservation and all required `FullConverges` clauses. |
| Cylindrical rigidity and parameter regularity | Reuse existing planar rigidity, source-supported variation and parametric transversality theorems. | Their hypotheses for the retained cylindrical members and the one selected relative family, preserving the selection order. |
| Final graph/count algebra | Existing local count and chain-complex interfaces already cover the abstract algebra. PaperLib's `JainUnitVectorFlowConjecture.exists_isUnitVectorFlow` takes the conjecture as a premise. | Actual finite native counts, compactified boundaries and weighted identities; no upstream proof of Jain is available through that theorem. |

Detailed source comparisons are in the [neck review](formal-papers-reuse/neck-review.md), [operator review](formal-papers-reuse/operators-review.md) and [topology review](formal-papers-reuse/topology-review.md). In particular, PaperLib's Gromov theorem concerns compact boundaryless domains with a fixed tame structure; it does not supply our strip ends, disc faces or full energy/class equality. Its global partial-homeomorphism gluing requires literal agreement of maps and inverses, and its compact-Lie slice theorem does not apply to real translations. These are hypothesis mismatches, not shortcuts for the missing native constructions.

The initial neck/gauge leads in the first receipt are preserved as historical source-only candidates. This broader consumer comparison supersedes the earlier suggestion to port them next. Candidate files were checked against pinned Git objects, including exact source bytes; that source-provenance check does not constitute a recursive kernel-axiom audit of unimported candidates.

## Reuse procedure and compatibility

1. Compare a candidate's full signature with the exact native consumer, including all retained witnesses, domains, weights and Hamiltonian terms.
2. Read its implementation and import closure. PaperLib's [`megatheorem` command](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Meta/Megatheorem.lean) introduces a private kernel axiom; successful compilation alone is insufficient for this project's standard-three-axiom requirement. Its broad axiom checker permits recognized megatheorems.
3. Extract a small justified component, retain attribution and upstream revision, and compile it against the current pins. Audit its recursive axioms and exported statements, then review the native adapter independently.
4. Update an active blueprint status only when the complete original action is proved. Supporting library results stay in source and evidence metadata.

Both projects use Lean `v4.36.0` and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. PaperLib pins TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, while this project retains `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. This integration needs no dependency update. The PaperLib subtree has 84,018 Lean modules and 15 case-colliding Lean path groups; on a case-insensitive filesystem, use pinned `git show REV:path` when exact source identity matters. The three upstream files used by the accepted ports have no such collision.

For subsequent searches, the upstream `scripts/search_paper_lib.py` supports declaration, signature, topic and module queries. Search a relevant subtree with `rg` first, then inspect the candidate and its dependencies. The unintegrated candidates have source-level review only; they have not received local recursive-axiom/build acceptance in this contribution.

## Third-party attribution

The transition port and audit counterexample adapt Google DeepMind's formal-papers, revision `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, under the [Apache License 2.0](../../LICENSE). Original sources are `PaperLib/Logic/Equiv/PartialEquiv.lean` (the `TripleCocycle` section) and `PaperLib/Topology/Homeomorph/OpenPartialHomeomorph/Gluing.lean` (the transition wrappers and `not_eqOnSource_triple_ofSet_real`). The port retains the proof arguments, narrows imports to Mathlib, renames declarations into `JainFirst.PaperLib`, and adds the project-specific quotient adapter. Original blob IDs and SHA-256 hashes are in the verification receipt.

The Newton port adapts only the `hbounds` proof at lines 138–162 of `PaperLib/Analysis/Calculus/PointwiseImplicit.lean`, under the same license and revision. It uses the project's right-inverse slice instead of upstream's global continuous linear equivalence, keeps the already supplied zero, and derives native dependent-space applications. The upper fixed-point distance bound also exists in Mathlib; the selected adaptation provides the convenient two-sided residual comparison at the actual native consumer. Its original blob ID and SHA-256 are in the campaign receipt.

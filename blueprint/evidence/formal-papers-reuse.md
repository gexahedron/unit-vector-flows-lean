# Selective reuse of PaperLib

Google DeepMind's [formal-papers / PaperLib](https://github.com/google-deepmind/formal-papers/tree/642cfe616ff9cac7357068d0bb3f4043ef4a7be6) has useful proof components for this project. The first integration ports the exact triple-chart transition law and applies it to the existing `RegularQuotientCoordinates` records. It supplies supporting lemmas for quotient-chart coherence; the native collar, coverage, compactification and final graph-theorem obligations keep their existing status.

## Implemented and checked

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

All five targeted strict builds passed. The [verification receipt](formal-papers-reuse.json) binds the source hashes, build receipts and recursive axiom inventory. The [independent review](formal-papers-reuse/referee.md) accepts the mathematical scope and domain restrictions. Builds cover the three new sources and two unchanged prerequisite modules; this is a scoped check, not a fresh whole-project compilation. No blueprint records, positions, generated blueprint views, manuscript, dependency pins or frozen umbrella imports are changed.

## Highest-value next uses

| Component at the pinned revision | Where it can help | Exact attachment still needed |
| --- | --- | --- |
| [`TauCeti.annular_neck_energy_decay`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Geometry/SymplecticFloer/NeckAnalysis.lean#L241) and `annular_neck_oscillation_le` | Minimal-disc preglue residuals and smoothing | Identify the actual neck, energy and frames; handle half-annulus boundaries and Hamiltonian forcing. Energy decay assumes C² and the unperturbed CR equation with quantitative taming/operator bounds. Oscillation additionally requires C³, a supplied mean-value bound and small energy. |
| [`DarbouxAtlas.exists_manifold_neck_oscillation`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Geometry/SymplecticFloer/ManifoldNeck.lean#L392) | Moving a neck estimate into one physical chart | Supply smoothness, the holomorphic equation, integrability and small area on the enlarged annulus `a/2 < abs(z-z₀) < 2b`, plus the chosen chart and basepoint in its inner ball. Preserve the actual retained weight and boundaries. |
| [`linearCROperator_gauge_equiv`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Geometry/Symplectic/LinearCauchyRiemann.lean#L1217) | Base exterior-operator and continuation frame comparisons | The identity retains the derivative-of-gauge term and assumes differentiability of both gauge and section in a normed complex fibre. For the chosen base dense-core transfer route, prove the exact compact-core boundary transport and Hamiltonian intertwining, and construct the bounded onto target gauge. These native attachments belong to the existing base/continuation lanes. |
| [`gromov_pseudoholomorphic_compactness`](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Geometry/SymplecticFloer/GromovCompactness.lean#L312) and its proof components | Reference proofs for remaining extraction/removal estimates | Its source and target are compact and boundaryless, with a fixed tame structure. The conclusion gives compact-open convergence away from a finite concentration set and sphere witnesses with energy lower bounds. Native strip ends, minimal-disc faces, full energy/class conservation and the configuration topology require their own proofs. |

General Newton continuity, abstract collar assembly, boundary parity and parametric transversality already have local implementations in `StrongParametricNewton.lean`, `CollarAssembly.lean`, `PSSClassCounts.lean` and `ParametricTransversality.lean`. Reusing those existing APIs leaves the remaining effort focused on their actual geometric hypotheses.

## Reuse procedure and compatibility

1. Compare a candidate's full signature with the exact native consumer, including all retained witnesses, domains, weights and Hamiltonian terms.
2. Read its implementation and import closure. PaperLib's [`megatheorem` command](https://github.com/google-deepmind/formal-papers/blob/642cfe616ff9cac7357068d0bb3f4043ef4a7be6/PaperLib/Meta/Megatheorem.lean) introduces a private kernel axiom; successful compilation alone is insufficient for this project's standard-three-axiom requirement. Its broad axiom checker permits recognized megatheorems.
3. Extract a small justified component, retain attribution and upstream revision, and compile it against the current pins. Audit its recursive axioms and exported statements, then review the native adapter independently.
4. Update an active blueprint status only when the complete original action is proved. Supporting library results stay in source and evidence metadata.

Both projects use Lean `v4.36.0` and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. PaperLib pins TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`, while this project retains `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. This integration needs no dependency update. The PaperLib subtree has 84,018 Lean modules and 15 case-colliding Lean path groups; on a case-insensitive filesystem, use pinned `git show REV:path` when exact source identity matters. The two adapted files have no such collision.

For subsequent searches, the upstream `scripts/search_paper_lib.py` supports declaration, signature, topic and module queries. Search a relevant subtree with `rg` first, then inspect the candidate and its dependencies. The unintegrated analytic leads above have source-level review only; they have not received a local recursive-axiom/build acceptance in this contribution.

## Third-party attribution

The transition port and audit counterexample adapt Google DeepMind's formal-papers, revision `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`, under the [Apache License 2.0](../../LICENSE). Original sources are `PaperLib/Logic/Equiv/PartialEquiv.lean` (the `TripleCocycle` section) and `PaperLib/Topology/Homeomorph/OpenPartialHomeomorph/Gluing.lean` (the transition wrappers and `not_eqOnSource_triple_ofSet_real`). The port retains the proof arguments, narrows imports to Mathlib, renames declarations into `JainFirst.PaperLib`, and adds the project-specific quotient adapter. Original blob IDs and SHA-256 hashes are in the verification receipt.

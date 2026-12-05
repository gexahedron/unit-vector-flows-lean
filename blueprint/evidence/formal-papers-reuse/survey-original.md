# PaperLib reuse against the native proof frontier

Source survey, 5 December 2026. This report is a source-level candidate assessment, not a Lean build or axiom audit. No source, blueprint status, or witness was changed. The current native contracts in `blueprint/milestones.json`, `leftover_plan.md`, and `blueprint/coordination.md` govern the scope; catalogue history does not create new tasks.

## Recommended immediate contribution: exact chart-transition domains

The smallest useful additive contribution is an adapter for the **existing** quotient charts, using PaperLib's triple-transition cocycle with its exact domain restriction. This supports `collar-coverage--collar-coherence`, but does not close it: native broken-strip/disc collars must still be constructed and identified on overlaps.

Upstream source: `PaperLib/Topology/Homeomorph/OpenPartialHomeomorph/Gluing.lean`.

- Line 166: `PaperLib.OpenPartialHomeomorph.symm_trans_trans_symm_trans_source`.
- Line 210: `PaperLib.OpenPartialHomeomorph.symm_trans_trans_symm_trans_eqOnSource_preimage`.
- Line 221: the corresponding `..._eqOnSource_restrOpen`.
- Line 242: `..._eqOnSource_of_inter_subset`, which requires the genuine overlap-inclusion premise.

For three charts `e₁ : OpenPartialHomeomorph Q X`, `e₂ : OpenPartialHomeomorph Q Y`, `e₃ : OpenPartialHomeomorph Q Z`, the precise source is

```lean
((e₁.symm.trans e₂).trans (e₂.symm.trans e₃)).source =
  (e₁.symm.trans e₃).source ∩ e₁.symm ⁻¹' e₂.source
```

The composite is source-equivalent to the direct transition **restricted** to `e₁.symm ⁻¹' e₂.source`. Dropping that restriction is false unless the middle chart covers the relevant overlap. Upstream includes a real-line counterexample, which is a useful regression case.

Local consumer:

- `JainFirst/Analysis/RegularRepresentedQuotient.lean:25`: `RegularQuotientCoordinates (D : X →L[ℝ] Y) (centre : Q) (Represents : X → Q → Prop)`, whose `chart` field at line 29 is `OpenPartialHomeomorph Q D.ker`.
- `JainFirst/Pairwise/NativeSelectedStageTransitionData.lean:60`: `ObservedNativeQuotient C centre`, with `chart : OpenPartialHomeomorph (Floer.StripModuli i o) X` at line 66. Its `representative` field at lines 84–87 ties each coordinate to a zero of the same completed physical section and the same original quotient point.
- `JainFirst/Pairwise/NativeSelectedStageObservedOverlap.lean:60`: `contDiffOn_observedNativeQuotient_transition` already proves smoothness of every pairwise transition between these observed charts, retaining the exact original quotient and physical representative fields.

A feasible implementation is a new `JainFirst/Analysis/RegularQuotientTransitionCocycle.lean` with the exact source identity and restricted source-equivalence specialized to three supplied `RegularQuotientCoordinates` records on the same `Q`. A second adapter can specialize it to three supplied `ObservedNativeQuotient` records after the generic result is checked. No chart or representative should be reselected. A same-point representative corollary can use the existing `rep_spec` / `representative` field.

I found no corresponding triple-domain theorem in the relevant `JainFirst/Analysis`, native quotient, or unconditional gluing sources. That is a scoped search, not a project-wide absence proof. The native overlap source is active work; keep this contribution additive and independently review exact claims before changing evidence metadata. No blueprint node should be promoted for this support lemma alone.

## Ranked remaining uses and their boundaries

### 2. Minimal-disc neck estimates and smoothing

Candidate source: `PaperLib/Geometry/SymplecticFloer/NeckAnalysis.lean:241`, `TauCeti.annular_neck_energy_decay`, together with `annular_neck_oscillation_le`; and `ManifoldNeck.lean:392`, `TauCeti.DarbouxAtlas.exists_manifold_neck_oscillation`.

The first result controls the derivative energy on the logarithmically shrunken annulus by `exp (-(2*c/(1+M)^2)*t)` times the original annular energy. Its hypotheses include a twice differentiable map on the whole closed annulus, the unperturbed equation `fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)`, a quantitative tame lower bound, and an operator-norm upper bound for `J`. The manifold result traps a sufficiently small-energy annulus in one Darboux chart and controls its oscillation.

Relevant actions: `face-pregluing--disc-residual`, `face-pregluing--disc-corrections`, and eventually `collar-coverage--disc-collar`. Their exact consumer is `NativeEndGluingAcceptance` in `JainFirst/NativeInterface/V2/Gluing.lean:38–77`: native maps in the original configuration carrier, physical Sobolev realizations at the retained weight, coverage, full convergence, and uniform actual-frame norm comparisons. The correction action explicitly requires solving the original Hamiltonian equation with the original boundaries and full chord ends.

Reuse plan: compare the annular estimate with the local disc preglue's actual conformal neck, then prove a map/energy/coordinate adapter for precisely that neck. Account for half-annulus boundary conditions, any reflection step, the Hamiltonian forcing, and the original weight. Existing proper-stage first-disc neck convergence is already proved; do not recreate or promote it. The annular theorem alone supplies neither a preglue, an inverse, nor a correction family.

### 3. Continuation and base-operator gauge comparisons

Candidate source: `PaperLib/Geometry/Symplectic/LinearCauchyRiemann.lean:1217`, `TauCeti.linearCROperator_gauge_equiv`, plus `linearCRGaugeTransform_trans` and `contDiffOn_linearCRGaugeTransform`.

For a differentiable complex-linear gauge `g : ℂ → (W ≃L[ℂ] W)`, it proves

```lean
linearCROperator (linearCRGaugeTransform g A) (fun ζ ↦ g ζ (s ζ)) z v =
  g z (linearCROperator A s z v)
```

The transformed coefficient retains the derivative-of-gauge term. This is a useful exact algebraic template for changing a physical Cauchy–Riemann frame.

Local consumers: `JainFirst/Pairwise/HamiltonianImageContinuationUniversal.lean:53`, `surjective_continuationWeightedUniversal_of_hamiltonianDirections`, still needs the actual state linearization, its Fredholm proof, interior CR tests, exact frame, and the same admissible family; and the base exterior-operator surjectivity obstruction in `blueprint/evidence/native-paper-frontier/base_inverse_onto_obstruction.json`.

Limits: a complex gauge on a trivial Euclidean bundle does not supply a bounded isomorphism of the exact native weighted completions, transport the physical Lagrangian boundary paths, or identify the original Hamiltonian derivative. Those are the real attachments. Both continuation analysis and base exterior surjectivity are claimed by other lanes; deliver the source lead to their owners instead of editing their sources. A generic standalone extracted gauge lemma would be safe, but the next useful native implementation belongs with those owners.

### 4. Low-dimensional compactification: useful proofs to consult, no direct theorem replacement

Candidates: `PaperLib/Geometry/SymplecticFloer/GromovCompactness.lean:312`, `TauCeti.gromov_pseudoholomorphic_compactness`; `BubbleAnalysis.lean:852`, `DarbouxAtlas.exists_connected_bubble_at_zero`; and `ManifoldNeck.lean` puncture-removal/plane-to-sphere theorems.

The compactness theorem assumes a compact boundaryless source surface and compact boundaryless target, a fixed tame structure, and a uniform area bound. It concludes a subsequence, a finite concentration set, a smooth limiting map, one nonconstant sphere witness through each concentration value, a quantum-energy lower bound, and compact-open convergence off the concentration set. This statement does not claim complete bubble-tree extraction, full energy equality, integral-class equality, all-chart-jet convergence, or native strip-end identification.

The active `ordinary-low-dimensional-compactification` requires the original native index-two strip configurations and their designated broken/minimal-disc limits. Its `FullConverges` relation in `JainFirst/NativeInterface/V2/Boundary.lean` also records equation, class, domain, side, node and end data. In addition, the proper-stage extraction/conservation work already provides much of the actual low-dimensional analytic input.

Use the upstream detailed proofs for a genuinely missing local removal or neck estimate after a statement comparison. Do not insert the closed-surface compactness theorem as a replacement for the current native strip compactification. No new standard-three-axiom claim was verified by this survey; source headers alone are not an audit.

## General results already present locally

These are attractive search hits but do not solve the remaining attachments:

- **Continuous Newton corrections:** `JainFirst/Unconditional/Gluing/StrongParametricNewton.lean:70`, `exists_continuous_sliceZero_of_strong`, already handles uniformly bounded, strongly continuous right inverses and unique continuous slice zeros. Norm-continuity of raw translations must not be assumed.
- **Open gluing images / inverse continuity:** `JainFirst/Unconditional/Gluing/CollarGluing.lean:32` proves one-dimensional invariance of domain; `FaceCollars.ofGluing` at line 114 turns supplied continuous injective native gluing families into collars. The needed native injectivity/coverage remains real work.
- **Compactification assembly:** `JainFirst/Unconditional/Gluing/CollarAssembly.lean:466`, `FaceCollars.exists_compactification`, constructs a compact Hausdorff first-countable half-line manifold from actual collars, the correct interior/face convergence identities, uniqueness of limits, and sequential compactness. `CollarAcceptance.lean:223` and `:252` connect this to `PaperFaithful.NativeCompactificationAcceptance`. A new abstract compactification library cannot supply these missing native premises.
- **Boundary parity:** `JainFirst/PSSClassCounts.lean:58`, `boundaryEven_of_compactification`, already applies `ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one` at line 70. `EvaluationCobordism.lean:41` and `Floer/PolygonGluing.lean:122` use the same theorem. The active parity node waits for the actual compactification and identification of its native boundary faces.
- **Parametric transversality:** PaperLib's `Geometry/Manifold/ParametricTransversality.lean:197`, `ContMDiff.dense_isRegularValue_param`, is finite-dimensional. Local `JainFirst/ParametricTransversality.lean:105` and `:135` already prove Haar-a.e. and residual regular-parameter results with Banach state/target and Fredholm derivatives. Switching to the finite-dimensional result would lose relevant scope.

## Integration recommendation

Keep the current Lean/Mathlib/TauCeti pins and the standard-three-axiom boundary. Start with one small, attributed and pinned source extraction or a narrowly compiled dependency slice; audit its recursively used declarations and exact consumer statements. Record the upstream revision and original declaration names. Build the exact chart-transition adapter first, then let the existing analytic owners consume the neck and gauge leads. This avoids a broad dependency migration and produces a concrete reusable result while preserving honest Open statuses.

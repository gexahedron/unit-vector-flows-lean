module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscCompactFeatureClosure
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Exact compact feature windows on a fixed native fibre, and the
standard disjoint-union topology for actual finite feature tags. -/

@[expose] public noncomputable section

open Function Metric Set Topology
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

/-- The disjoint-union topology uses the actual fixed feature-space
topology in every tagged component. -/
abbrev constantSigmaFeatureTopology (ι X : Type) [TopologicalSpace X] :
    TopologicalSpace (Σ _ : ι, X) :=
  @instTopologicalSpaceSigma ι (fun _ : ι ↦ X)
    (fun _ : ι ↦ inferInstanceAs (TopologicalSpace X))

theorem isCompact_constantSigma_feature_fibre {ι X : Type} [TopologicalSpace X]
    {K : Set (Σ _ : ι, X)} (hK : @IsCompact (Σ _ : ι, X) (constantSigmaFeatureTopology ι X) K)
    (i : ι) :
    IsCompact ((Sigma.mk i) ⁻¹' K) :=
  (@Topology.IsClosedEmbedding.sigmaMk ι (fun _ : ι ↦ X)
    (fun _ : ι ↦ inferInstanceAs (TopologicalSpace X)) i).isCompact_preimage hK

theorem isCompact_constantSigma_feature_union {ι X : Type} [Finite ι] [TopologicalSpace X]
    {K : ι → Set X} (hK : ∀ i, IsCompact (K i)) :
    @IsCompact (Σ _ : ι, X) (constantSigmaFeatureTopology ι X) ((univ : Set ι).sigma K) :=
  @Set.isCompact_sigma ι (fun _ : ι ↦ X) (fun _ : ι ↦ inferInstanceAs (TopologicalSpace X))
    (univ : Set ι) K Set.finite_univ (fun i _ ↦ hK i)

theorem isOpen_constantSigma_feature_union {ι X : Type} [TopologicalSpace X]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) :
    @IsOpen (Σ _ : ι, X) (constantSigmaFeatureTopology ι X) ((univ : Set ι).sigma U) := by
  refine (@isOpen_sigma_iff ι (fun _ : ι ↦ X)
    (fun _ : ι ↦ inferInstanceAs (TopologicalSpace X)) ((univ : Set ι).sigma U)).2 ?_
  intro i
  have h : (Sigma.mk i) ⁻¹' ((univ : Set ι).sigma U) = U i := by
    ext x
    simp only [mem_preimage,mem_sigma_iff,mem_univ,true_and]
  rw [h]
  exact hU i

variable {B E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth coefficients on one open neighbourhood of a compact set of
the genuine finite background variables and one physical fibre ball. -/
structure ActualFiniteFaceCoefficientWindow (r : ℝ)
    (G : B × E → E →L[ℝ] E) (Z : B × E → E) where
  compactBackground : Set B
  openBackground : Set B
  compact : IsCompact compactBackground
  isOpen : IsOpen openBackground
  subset_open : compactBackground ⊆ openBackground
  principal_smooth : ContDiffOn ℝ ∞ G (openBackground ×ˢ ball 0 r)
  zeroth_smooth : ContDiffOn ℝ ∞ Z (openBackground ×ˢ ball 0 r)

theorem exists_actualFiniteFaceCoefficientWindow_of_compact_input
    [FiniteDimensional ℝ E] {r : ℝ} (hr : 0 ≤ r)
    {S : Set B} {K Ω : Set (B × E)} (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (hS : S ×ˢ closedBall (0 : E) r ⊆ K)
    (G : B × E → E →L[ℝ] E) (Z : B × E → E)
    (hG : ContDiffOn ℝ ∞ G Ω) (hZ : ContDiffOn ℝ ∞ Z Ω) :
    ∃ R : ActualFiniteFaceCoefficientWindow r G Z, S ⊆ R.compactBackground := by
  obtain ⟨hCl,U,hU,hCU,hDom⟩ := exists_compact_feature_closure_open_fibre_domain hr hK hΩ hKΩ hS
  exact ⟨⟨closure S,U,hCl,hU,hCU,hG.mono hDom,hZ.mono hDom⟩,subset_closure⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.isCompact_constantSigma_feature_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_constantSigma_feature_fibre
/-- info: 'JainFirst.Unconditional.DiscNonlinear.isCompact_constantSigma_feature_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isCompact_constantSigma_feature_union
/-- info: 'JainFirst.Unconditional.DiscNonlinear.isOpen_constantSigma_feature_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isOpen_constantSigma_feature_union
/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_actualFiniteFaceCoefficientWindow_of_compact_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_actualFiniteFaceCoefficientWindow_of_compact_input

end JainFirst.Unconditional.DiscNonlinear

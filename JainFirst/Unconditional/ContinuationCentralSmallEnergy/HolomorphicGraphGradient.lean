module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.AffineCharts
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-! The confined derivative estimate on the autonomous holomorphic graph.
It uses the original Lagrangian boundary in the graph target and the
unperturbed area density there. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M F B N Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace B] {I' : ModelWithCorners ℝ F B} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace B N] [IsManifold I' ∞ N]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Idom" => 𝓘(ℝ, R2)

theorem exists_confined_holomorphic_graph_gradient
    (hf : form.IsNondegenerate) {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i)
    (hie : IsEmbedding i) {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {j : N → M} (hj : hf.IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    {K : Set M} (hK : IsCompact K) {D : Set R2} (hD : IsCompact D) (hDH : D ⊆ upperHalf) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ⦃w : R2 → M⦄ ⦃z : R2⦄ ⦃r : ℝ⦄,
      0 < r → z ∈ upperHalf → ball z r ∩ upperHalf ⊆ D →
      ContMDiffOn Idom I 3 w (ball z r ∩ upperHalf) →
      (∀ y ∈ ball z r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt (w y)) (mfderiv Idom I w y).toLinearMap) →
      (∀ y ∈ ball z r, y.2 = 0 → w y ∈ range j) →
      MapsTo w (ball z r ∩ upperHalf) K →
      IntegrableOn (form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w)
        (ball z r ∩ upperHalf) →
      r ^ 2 + ∫ y in ball z r ∩ upperHalf,
        form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ w) upperHalf z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ y in ball z r ∩ upperHalf,
          form.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w y) := by
  let U : Set R2 := univ
  have hU : IsOpen U := isOpen_univ
  have hDU : D ⊆ reflectDomain U := fun q hq ↦
    inter_upperHalf_subset_reflectDomain U ⟨mem_univ _, hDH hq⟩
  let J' : ContMDiffAlmostComplexStructureFamily I M Idom R2 ⊤ :=
    ContMDiffAlmostComplexStructureFamily.const (J.toContMDiff ⊤)
  have hJe : ∀ (q : R2) x, J'.almostComplexStructureAt (q, x) = J.almostComplexStructureAt x := by
    intro q x
    apply AlmostComplexStructure.ext
    intro v
    rw [ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap]
    change (J'.toEndomorphism (q,x)) v = (J.toEndomorphism x) v
    erw [show J' = ContMDiffAlmostComplexStructureFamily.const (J.toContMDiff ⊤) from rfl,
      ContMDiffAlmostComplexStructureFamily.const_toEndomorphism_apply,
      SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply]
    rfl
  have hdata : HalfChartDataConvergeWithin form (fun _ _ ↦ J.almostComplexStructureAt)
      stripZero stripZero U := by
    apply halfChartDataConvergeWithin_const U ?_
      (contDiffOn_stripZero hf OnePoint.infty) (contDiffOn_stripZero hf OnePoint.infty)
    intro α
    have he : (fun q x ↦ J'.almostComplexStructureAt (q, x)) = fun _ ↦ J.almostComplexStructureAt :=
      funext fun q ↦ funext fun x ↦ hJe q x
    rw [← he]
    exact (contDiffOn_almostComplexInChartAt_family J' α).of_le (by simp)
  obtain ⟨δ, hδ, C, hC, hev⟩ := ContinuationEndWindowPassage.confined_half_reading_gradient
    hf hi hie hJ hj hClosed hK (isOpen_reflectDomain hU) hD hDU hDH
    (halfChartDataConverge_reflectDomain hU hdata)
    (fun _ _ _ x ↦ (hf.tames_iff.1 hJ) x) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨p, hp⟩ := hev.exists
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro w z r hr hz hball hw he hL hconf hInt hE
  refine hp hr hz hball hw ?_ hL hconf hInt hE
  intro y hy hy0
  have hd : form.perturbedMFDeriv (stripZero p) (stripZero p) w y =
      mfderiv Idom I w y := by
    apply ContinuousLinearMap.ext
    intro a
    rw [SmoothTwoForm.perturbedMFDeriv_apply]
    change _ - a.1 • form.hamiltonianVectorField (fun _ ↦ 0) (w y) -
      a.2 • form.hamiltonianVectorField (fun _ ↦ 0) (w y) = _
    rw [SmoothTwoForm.hamiltonianVectorField_const]
    erw [smul_zero, sub_zero, smul_zero, sub_zero]
    rfl
  rw [hd]
  exact he y hy hy0

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_confined_holomorphic_graph_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_confined_holomorphic_graph_gradient

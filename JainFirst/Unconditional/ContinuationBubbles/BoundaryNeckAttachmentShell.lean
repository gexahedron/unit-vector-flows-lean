module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShellGradient
public import JainFirst.Pairwise.TrineHeightCriticalNeckOscillation
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Fixed-modulus boundary shells have small diameter in the original
embedded target. This is the chart-independent short estimate used at
the outermost exit radius. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem boundaryNeckHalfAnnulus_isCompact (z₀ : ℂ) (a b : ℝ) :
    IsCompact (boundaryNeckHalfAnnulus z₀ a b) := by
  have hnorm : Continuous fun z : ℂ ↦ ‖z-z₀‖ := by fun_prop
  exact (isCompact_closedBall z₀ b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_im).inter
      ((isClosed_le continuous_const hnorm).inter (isClosed_le hnorm continuous_const)))
    (fun z hz ↦ mem_closedBall_iff_norm.2 hz.2.2)

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

include I in
omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem boundary_neck_integrable_area {u : ℂ → M} {Ω T : Set ℂ}
    (hΩ : IsOpen Ω) (hu : ContMDiffOn IC I 3 u (HP ∩ Ω))
    (hT : IsCompact T) (hTO : T ⊆ HP ∩ Ω) :
    IntegrableOn (boundaryAreaDensity form u HP) T := by
  have hD : UniqueDiffOn ℝ (HP ∩ Ω) := (uniqueDiffOn_setOfPred_le_im 0).inter hΩ
  refine ContinuousOn.integrableOn_compact hT
    (((StableExtraction.continuousOn_boundaryAreaDensity form hD
      (hu.of_le (by norm_num))).mono hTO).congr ?_)
  intro z hz
  simp only [boundaryAreaDensity,mfderivWithin_inter (hΩ.mem_nhds (hTO hz).2)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem boundary_neck_area_nonneg (hJ : form.Tames J) {u : ℂ → M} {z : ℂ}
    (hCR : mfderivWithin IC I u HP z Complex.I =
      J (u z) (mfderivWithin IC I u HP z (1 : ℂ))) :
    0 ≤ boundaryAreaDensity form u HP z := by
  rw [boundaryAreaDensity,hCR]
  by_cases h : mfderivWithin IC I u HP z (1 : ℂ) = 0
  · simp [h]
  · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ h).le

theorem exists_boundary_neck_shell_oscillation
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {u : ℂ → M} {Ω : Set ℂ}, IsOpen Ω →
      ContMDiffOn IC I 3 u (HP ∩ Ω) →
      (∀ w ∈ HP ∩ Ω, mfderivWithin IC I u HP w Complex.I =
        J (u w) (mfderivWithin IC I u HP w (1 : ℂ))) →
      (∀ w ∈ Ω, w.im = 0 → u w ∈ range j) →
      MapsTo u (HP ∩ Ω) K → ∀ {z₀ : ℂ} {a b : ℝ}, z₀.im = 0 → 0 < a → a ≤ b →
      boundaryNeckHalfAnnulus z₀ (a/2) (2*b) ⊆ Ω →
      (∫ w in boundaryNeckHalfAnnulus z₀ (a/2) (2*b), boundaryAreaDensity form u HP w) < δ →
      ∀ r ∈ Icc a b, ∀ x ∈ boundaryNeckHalfAnnulus z₀ a b, r/2 ≤ ‖x-z₀‖ → ‖x-z₀‖ ≤ r →
        ∀ y ∈ boundaryNeckHalfAnnulus z₀ a b, r/2 ≤ ‖y-z₀‖ → ‖y-z₀‖ ≤ r →
          dist (e (u x)) (e (u y)) ≤ η := by
  let C := 2 * (Real.pi + 1)
  let ξ := η / C
  have hC : 0 < C := by dsimp [C]; positivity
  have hξ : 0 < ξ := div_pos hη hC
  obtain ⟨δ,hδ,hGrad⟩ := exists_boundary_neck_small_scaled_gradient hω hJ hL hLC he heS hK hξ
  refine ⟨δ,hδ,?_⟩
  intro u Ω hΩ hu hCR huL huK z₀ a b hz₀ ha hab hWide hMass r hr x hx hxLo hxHi y hy hyLo hyHi
  let S := boundaryNeckHalfAnnulus z₀ a b
  let T := boundaryNeckHalfAnnulus z₀ (a/2) (2*b)
  have hTΩ : T ⊆ HP ∩ Ω := fun _ hz ↦ ⟨hz.1,hWide hz⟩
  have hST : S ⊆ T := fun _ hz ↦ ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hSk : IsCompact T := boundaryNeckHalfAnnulus_isCompact _ _ _
  have hInt := boundary_neck_integrable_area (form := form) hΩ hu hSk hTΩ
  have hNonneg (z : ℂ) (hz : z ∈ T) : 0 ≤ boundaryAreaDensity form u HP z :=
    boundary_neck_area_nonneg hJ (hCR z (hTΩ hz))
  have hBall (z : ℂ) (hz : z ∈ S) : HP ∩ closedBall z (‖z-z₀‖/2) ⊆ T := by
    intro w hw
    have hzw : ‖w-z‖ ≤ ‖z-z₀‖/2 := by simpa only [mem_closedBall,dist_eq_norm] using hw.2
    have hlo := norm_sub_le_norm_sub_add_norm_sub z w z₀
    have hhi := norm_sub_le_norm_sub_add_norm_sub w z z₀
    rw [norm_sub_rev z w] at hlo
    exact ⟨hw.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hD (z : ℂ) (hz : z ∈ S) : DifferentiableWithinAt ℝ (e ∘ u) HP z := by
    have heU : ContDiffOn ℝ 3 (e ∘ u) (HP ∩ Ω) :=
      contMDiffOn_iff_contDiffOn.mp ((heS.of_le (by simp)).comp_contMDiffOn hu)
    exact (differentiableWithinAt_inter (hΩ.mem_nhds (hTΩ (hST hz)).2)).1
      ((heU z (hTΩ (hST hz))).differentiableWithinAt (by norm_num))
  have hB (z : ℂ) (hz : z ∈ S) : ‖z-z₀‖ * ‖fderivWithin ℝ (e ∘ u) HP z‖ ≤ ξ := by
    have hMass' := setIntegral_mono_set hInt (ae_restrict_of_forall_mem hSk.measurableSet hNonneg)
      (hBall z hz).eventuallySubset
    exact (hGrad hΩ hu hCR huL huK hz.1 (ha.trans_le hz.2.1)
      ((hBall z hz).trans hWide) (hInt.mono_set (hBall z hz)) (hMass'.trans_lt hMass)).le
  let a' := max a (r/2)
  have ha' : 0 < a' := ha.trans_le (le_max_left _ _)
  have hr₀ : 0 < r := ha.trans_le hr.1
  have hrA' : r ≤ 2*a' := by linarith [le_max_right a (r/2)]
  have hSub : boundaryNeckHalfAnnulus z₀ a' r ⊆ S :=
    fun _ hz ↦ ⟨hz.1,(le_max_left _ _).trans hz.2.1,hz.2.2.trans hr.2⟩
  have h := StripCompactness.halfAnnulus_norm_sub_le_of_weighted_derivative_bound
    (u := e ∘ u) (K := 2*ξ) (α := a') (β := 0) (γ := (1 : ℝ))
    (by positivity) ha'.le le_rfl one_pos ha' hz₀
    (fun z hz hlo hhi ↦ hD z (hSub ⟨hz,hlo,hhi⟩))
    (fun z hz hlo hhi ↦ by
      have hp : 0 < ‖z-z₀‖ := ha'.trans_le hlo
      apply (le_div_iff₀ hp).2
      rw [mul_comm]
      refine (hB z (hSub ⟨hz,hlo,hhi⟩)).trans ?_
      have hp' : 1/2 ≤ a'/‖z-z₀‖ := by
        apply (le_div_iff₀ hp).2
        linarith
      simp only [mul_zero,Real.rpow_one,add_zero]
      nlinarith [mul_nonneg hξ.le (sub_nonneg.mpr hp')])
    (w₁ := x) (w₂ := y) ⟨hx.1,max_le hx.2.1 hxLo,hxHi⟩
    ⟨hy.1,max_le hy.2.1 hyLo,hyHi⟩
  rw [dist_eq_norm]
  refine h.trans_eq ?_
  rw [div_self ha'.ne',mul_zero,Real.one_rpow,Real.zero_rpow one_ne_zero,add_zero,
    div_one,mul_one]
  change 2 * (η / C) * (Real.pi + 1) = η
  dsimp [C]
  field_simp [ne_of_gt (by positivity : 0 < Real.pi+1)]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_shell_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_shell_oscillation

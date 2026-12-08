module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualConfinement

/-! On the original compact-confined boundary graph, a residual neck
either has arbitrarily prescribed small area or carries a charged ball at
a fixed fraction of its radial distance. The latter is deliberately not
yet a statement about a new (o(r))-scale bubble chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_boundary_neck_small_area_or_charged_ball
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (hLC : IsClosed (range j))
    {e : M → W} (he : IsSmoothEmbedding I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) (p : N) :
    ∃ η > 0, ∀ {θ : ℝ}, 0 < θ → ∃ δ > 0,
      ∀ {u : ℂ → M} {O : Set ℂ}, IsOpen O →
      ContMDiffOn IC I 3 u (HP ∩ O) → MapsTo u (HP ∩ O) K →
      (∀ z ∈ O, z.im = 0 → u z ∈ range j) →
      (∀ z ∈ HP ∩ O, mfderivWithin IC I u HP z Complex.I =
        J (u z) (mfderivWithin IC I u HP z (1 : ℂ))) →
      ∀ {z₀ : ℂ} {a b : ℝ}, z₀.im = 0 → 0 < a → a ≤ b →
      boundaryNeckHalfAnnulus z₀ (a/2) (2*b) ⊆ O →
      dist (e (u (z₀ + (b : ℂ)))) (e (j p)) < η →
      (∫ z in boundaryNeckHalfAnnulus z₀ a b,boundaryAreaDensity form u HP z) < θ ∨
      ∃ z ∈ boundaryNeckHalfAnnulus z₀ a b,
        δ ≤ ∫ w in HP ∩ closedBall z (‖z-z₀‖/2),boundaryAreaDensity form u HP w := by
  obtain ⟨η,hη,ξ₀,hξ₀,A,hA,hArea⟩ := exists_boundary_neck_area_le_of_scaled_gradient hω hJ hL he p
  refine ⟨η,hη,?_⟩
  intro θ hθ
  let ξ := min ξ₀ (√(θ/(2*A)))
  have hξ : 0 < ξ := lt_min hξ₀ (Real.sqrt_pos.2 (by positivity))
  obtain ⟨δ,hδ,hD⟩ := exists_boundary_neck_small_scaled_gradient hω hJ hL hLC
    he.isEmbedding he.contMDiff hK hξ
  refine ⟨δ,hδ,?_⟩
  intro u O hO hu huK huL hCR z₀ a b hz₀ ha hab hWide hAnchor
  by_cases hBad : ∃ z ∈ boundaryNeckHalfAnnulus z₀ a b,
      δ ≤ ∫ w in HP ∩ closedBall z (‖z-z₀‖/2),boundaryAreaDensity form u HP w
  · exact Or.inr hBad
  left
  push Not at hBad
  let S := boundaryNeckHalfAnnulus z₀ a b
  let T := boundaryNeckHalfAnnulus z₀ (a/2) (2*b)
  have hTΩ : T ⊆ HP ∩ O := fun _ hz ↦ ⟨hz.1,hWide hz⟩
  have hST : S ⊆ T := fun _ hz ↦ ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hb : 0 < b := ha.trans_le hab
  have hInt := boundary_neck_integrable_area (form := form) hO hu
    (boundaryNeckHalfAnnulus_isCompact z₀ (a/2) (2*b)) hTΩ
  have hBall (z : ℂ) (hz : z ∈ S) : HP ∩ closedBall z (‖z-z₀‖/2) ⊆ T := by
    intro w hw
    have hzw : ‖w-z‖ ≤ ‖z-z₀‖/2 := by simpa only [mem_closedBall,dist_eq_norm] using hw.2
    have hlo := norm_sub_le_norm_sub_add_norm_sub z w z₀
    have hhi := norm_sub_le_norm_sub_add_norm_sub w z z₀
    rw [norm_sub_rev z w] at hlo
    exact ⟨hw.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hG (z : ℂ) (hz : z ∈ S) : ‖z-z₀‖ * ‖fderivWithin ℝ (e ∘ u) HP z‖ ≤ ξ :=
    (hD hO hu hCR huL huK hz.1 (ha.trans_le hz.2.1)
      ((hBall z hz).trans hWide) (hInt.mono_set (hBall z hz)) (hBad z hz)).le
  have hR := hArea hO hu huL hCR hz₀ ha hab hξ.le (min_le_left _ _)
    (hST.trans hWide) hAnchor hG
  refine (le_abs_self _).trans_lt (hR.trans_lt ?_)
  have hs : ξ^2 ≤ θ/(2*A) := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ θ/(2*A))]
    gcongr
    exact min_le_right _ _
  refine (mul_le_mul_of_nonneg_left hs hA.le).trans_lt ?_
  rw [show A*(θ/(2*A)) = θ/2 by field_simp [hA.ne']]
  linarith

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_small_area_or_charged_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_small_area_or_charged_ball

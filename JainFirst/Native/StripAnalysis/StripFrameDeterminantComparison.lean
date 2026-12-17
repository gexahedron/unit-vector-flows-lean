module

public import JainFirst.Native.StripAnalysis.StripSymplecticBoundaryDeterminant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Order.IntermediateValue

/-! The orientation changes between continuous real boundary frames have fixed sign. -/

public noncomputable section

open Filter Function Matrix Set TauCeti
open scoped Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {F V X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace X]

/-- Change of basis between injective frames spanning the same plane. -/
@[expose] def stripFrameChange (A B : F →L[ℝ] V) (hA : Injective A) (hB : Injective B)
    (h : B.range = A.range) : F ≃ₗ[ℝ] F :=
  ((LinearEquiv.ofInjective B.toLinearMap hB).trans (LinearEquiv.ofEq _ _ h)).trans
    (LinearEquiv.ofInjective A.toLinearMap hA).symm

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ V] in
/-- A frame followed by its change of coordinates is the other frame. -/
theorem stripFrameChange_apply (A B : F →L[ℝ] V) (hA : Injective A) (hB : Injective B)
    (h : B.range = A.range) (x : F) : A (stripFrameChange A B hA hB h x) = B x := by
  change (↑((LinearEquiv.ofInjective A.toLinearMap hA) (stripFrameChange A B hA hB h x)) : V) = _
  simp only [stripFrameChange, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

omit [FiniteDimensional ℝ F] in
/-- The determinant of the change of real frame is continuous through a family
of moving planes. A fixed left inverse at each point supplies local coordinates. -/
theorem continuous_det_stripFrameChange {A B : X → F →L[ℝ] V}
    (hA : Continuous A) (hB : Continuous B) (hAi : ∀ x, Injective (A x)) (hBi : ∀ x, Injective (B x))
    (h : ∀ x, (B x).range = (A x).range) :
    Continuous fun x ↦ LinearMap.det (stripFrameChange (A x) (B x) (hAi x) (hBi x) (h x)).toLinearMap := by
  classical
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  obtain ⟨L, hL⟩ := (A x₀).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hAi x₀))
  let T := L.toContinuousLinearMap
  let dA := fun x ↦ (T ∘L A x).det
  let dB := fun x ↦ (T ∘L B x).det
  have hAc : Continuous dA := ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp hA)
  have hBc : Continuous dB := ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp hB)
  have hAx : dA x₀ = 1 := by
    change LinearMap.det (L ∘ₗ (A x₀).toLinearMap) = 1
    rw [hL, LinearMap.det_id]
  have hA₀ : dA x₀ ≠ 0 := hAx ▸ one_ne_zero
  refine (hBc.continuousAt.div hAc.continuousAt hA₀).congr_of_eventuallyEq ?_
  filter_upwards [hAc.continuousAt (isOpen_ne.mem_nhds hA₀)] with x hx
  have hEq : (T ∘L B x).toLinearMap =
      (T ∘L A x).toLinearMap ∘ₗ (stripFrameChange (A x) (B x) (hAi x) (hBi x) (h x)).toLinearMap := by
    ext y
    change T (B x y) = T (A x (stripFrameChange (A x) (B x) (hAi x) (hBi x) (h x) y))
    rw [stripFrameChange_apply]
  have hDet := congrArg LinearMap.det hEq
  change dB x = _ at hDet
  rw [LinearMap.det_comp] at hDet
  change _ = dB x / dA x
  change dB x = dA x * _ at hDet
  rw [hDet, mul_div_cancel_left₀ _ (show dA x ≠ 0 from hx)]

private theorem stripFrame_range_le_of_dense {D : Set X} (hD : Dense D)
    {A B : X → F →L[ℝ] V} (hA : Continuous A) (hB : Continuous B) (hAi : ∀ x, Injective (A x))
    (h : ∀ x ∈ D, (B x).range ≤ (A x).range) (x₀ : X) : (B x₀).range ≤ (A x₀).range := by
  obtain ⟨L, hL⟩ := (A x₀).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hAi x₀))
  let T := L.toContinuousLinearMap
  let C := fun x ↦ T ∘L A x
  have hC : Continuous C := continuous_const.clm_comp hA
  have hC₀ : C x₀ = 1 := by
    ext v
    change (L ∘ₗ (A x₀).toLinearMap) v = LinearMap.id v
    rw [hL]
  have hI : ContinuousAt (fun x ↦ (C x).inverse) x₀ := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    have hi : ContinuousAt (Ring.inverse : (F →L[ℝ] F) → (F →L[ℝ] F)) (C x₀) := by
      rw [hC₀]
      exact NormedRing.inverse_continuousAt (1 : (F →L[ℝ] F)ˣ)
    exact hi.comp hC.continuousAt
  let B₁ := fun x ↦ A x ∘L ((C x).inverse ∘L (T ∘L B x))
  have hB₁ : ContinuousAt B₁ x₀ := hA.continuousAt.clm_comp
    (hI.clm_comp (continuousAt_const.clm_comp hB.continuousAt))
  have hu : ∀ᶠ x in 𝓝 x₀, IsUnit (C x) :=
    hC.continuousAt (Units.isOpen.mem_nhds (hC₀.symm ▸ isUnit_one))
  have he : B₁ =ᶠ[𝓝[D] x₀] B := by
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hdx
    obtain ⟨u, hu⟩ := hx
    have hInv : (C x).IsInvertible := ⟨ContinuousLinearEquiv.unitsEquiv _ _ u, hu⟩
    ext v
    have hv : B x v ∈ (A x).range := h x hdx ⟨v, rfl⟩
    obtain ⟨w, hw⟩ := hv
    change A x ((C x).inverse (T (B x v))) = B x v
    change A x w = B x v at hw
    rw [← hw]
    have hW := DFunLike.congr_fun hInv.inverse_comp_self w
    change (C x).inverse (T (A x w)) = w at hW
    rw [hW]
  have : NeBot (𝓝[D] x₀) := mem_closure_iff_nhdsWithin_neBot.mp (hD x₀)
  have hEq : B₁ x₀ = B x₀ := tendsto_nhds_unique
    (hB₁.continuousWithinAt.tendsto.congr' he) hB.continuousWithinAt.tendsto
  rintro y ⟨v, rfl⟩
  exact ⟨(C x₀).inverse (T (B x₀ v)), DFunLike.congr_fun hEq v⟩

/-- Continuous injective frames spanning the same planes on a dense set have
identical ranges everywhere. This includes the two compactified strip ends. -/
theorem stripFrame_range_eq_of_dense {D : Set X} (hD : Dense D) {A B : X → F →L[ℝ] V}
    (hA : Continuous A) (hB : Continuous B) (hAi : ∀ x, Injective (A x)) (hBi : ∀ x, Injective (B x))
    (h : ∀ x ∈ D, (B x).range = (A x).range) (x : X) : (B x).range = (A x).range :=
  le_antisymm (stripFrame_range_le_of_dense hD hA hB hAi (fun x hx ↦ (h x hx).le) x)
    (stripFrame_range_le_of_dense hD hB hA hBi (fun x hx ↦ (h x hx).ge) x)

/-- A continuous nonzero real function on a connected base has the same sign
at any two points, in the form of positive product. -/
theorem mul_pos_of_continuous_ne_zero [PreconnectedSpace X] {f : X → ℝ}
    (hf : Continuous f) (h : ∀ x, f x ≠ 0) (x y : X) : 0 < f x * f y := by
  have same (x y : X) (hx : 0 < f x) : 0 < f y := by
    by_contra! hy
    obtain ⟨z, hz⟩ := intermediate_value_univ y x hf ⟨hy, hx.le⟩
    exact h z hz
  rcases lt_or_gt_of_ne (h x) with hx | hx
  · have hy : f y < 0 := lt_of_le_of_ne (le_of_not_gt fun hy ↦ hx.not_ge (same y x hy).le) (h y)
    exact mul_pos_of_neg_of_neg hx hy
  · exact mul_pos hx (same x y hx)

/-- Ordered symplectic pairing determinants transform by the product of the
ordinary real determinants of the two frame changes. -/
theorem det_symplecticBoundaryPairingMatrix_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Type*} [AddCommGroup W] [Module ℝ W] (ω : SymplecticForm W)
    (A B : (ι → ℝ) →ₗ[ℝ] W) (C D : (ι → ℝ) →ₗ[ℝ] ι → ℝ) :
    (symplecticBoundaryPairingMatrix ω (A ∘ₗ C) (B ∘ₗ D)).det =
      LinearMap.det C * (symplecticBoundaryPairingMatrix ω A B).det * LinearMap.det D := by
  let g := ω.toBilinForm.comp A B
  have h : symplecticBoundaryPairingMatrix ω (A ∘ₗ C) (B ∘ₗ D) = (g.comp C D).toMatrix' := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix'_apply]
    rfl
  have hG : g.toMatrix' = symplecticBoundaryPairingMatrix ω A B := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix'_apply]
    rfl
  rw [h, LinearMap.BilinForm.toMatrix'_comp, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    hG, LinearMap.det_toMatrix', LinearMap.det_toMatrix']

end JainFirst.Native.StripAnalysis



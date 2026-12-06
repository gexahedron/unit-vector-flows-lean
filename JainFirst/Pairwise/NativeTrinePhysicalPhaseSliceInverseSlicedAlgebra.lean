module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseQuantitativeSplit

/-! A two-dimensional centre kernel and the actual quantitative columns
give an honest sliced inverse, exact range, and augmented invertibility.
No continuity of seed inverses is used. -/

@[expose] public noncomputable section

open Function Set
open ContinuousLinearMap

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "H" => (ℝ × ℝ)

/-- The forward bounds and no-third-direction estimate give the actual
uniform right inverse with exactly the slice as range. The full augmented
operator is also an isomorphism, so its unique inverse is the quantity
to transport in the next neck-continuity argument. -/
theorem exists_quantitative_physicalSliceInverse
    (D : X →L[ℝ] Y) (Q : Y →L[ℝ] X) (Λ : X →L[ℝ] H) (U : H →L[ℝ] X)
    (hQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hFinite : FiniteDimensional ℝ D.ker) (hDim : Module.finrank ℝ D.ker ≤ 2)
    (hSmall : ‖Λ.comp U - ContinuousLinearMap.id ℝ H‖ +
      ‖Λ‖ * (‖Q‖ * ‖D.comp U‖) ≤ 1 / 2) :
    ∃ R : Y →L[ℝ] X, D.comp R = ContinuousLinearMap.id ℝ Y ∧
      R.range = Λ.ker ∧ InjOn D (Λ.ker : Set X) ∧ (D.prod Λ).IsInvertible ∧
      Module.finrank ℝ D.ker = 2 ∧ ‖R‖ ≤ (1 + (2 * (‖U‖ + ‖Q‖ * ‖D.comp U‖)) * ‖Λ‖) * ‖Q‖ := by
  let : FiniteDimensional ℝ D.ker := hFinite
  obtain ⟨V,hDV,hΛV,hV⟩ := exists_quantitative_physicalKernelLift D Q Λ U hQ hSmall
  let L : D.ker →ₗ[ℝ] H := (Λ.comp D.ker.subtypeL).toLinearMap
  have hL : Surjective L := by
    intro x
    refine ⟨⟨V x, ?_⟩, ?_⟩
    · exact DFunLike.congr_fun hDV x
    · exact DFunLike.congr_fun hΛV x
  have hTarget : Module.finrank ℝ H = 2 := by rw [Module.finrank_prod]; simp
  have hRank : Module.finrank ℝ D.ker = Module.finrank ℝ H :=
    le_antisymm (hDim.trans_eq hTarget.symm) (LinearMap.finrank_le_finrank_of_surjective hL)
  have hInj : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRank).mpr hL
  have hZero (x : X) (hDx : D x = 0) (hΛx : Λ x = 0) : x = 0 := by
    have hh : L ⟨x,hDx⟩ = L 0 := by simpa [L] using hΛx
    exact congrArg Subtype.val (hInj hh)
  have hSlice : InjOn D (Λ.ker : Set X) := by
    intro x hx y hy he
    apply sub_eq_zero.mp
    apply hZero
    · rw [map_sub, he, sub_self]
    · rw [map_sub, show Λ x = 0 from hx, show Λ y = 0 from hy, sub_self]
  obtain ⟨R,hDR,hΛR,hR⟩ := exists_quantitative_rightInverse_into_physicalSlice D Q Λ V hQ hDV hΛV
  have hRange : R.range = Λ.ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact DFunLike.congr_fun hΛR y
    · intro hx
      refine ⟨D x, hSlice ?_ hx ?_⟩
      · exact DFunLike.congr_fun hΛR (D x)
      · exact DFunLike.congr_fun hDR (D x)
  let A := D.prod Λ
  let B : (Y × H) →L[ℝ] X :=
    R.comp (ContinuousLinearMap.fst ℝ Y H) + V.comp (ContinuousLinearMap.snd ℝ Y H)
  have hRight : RightInverse B A := by
    rintro ⟨y,s⟩
    have h₀ : D (R y) = y := DFunLike.congr_fun hDR y
    have h₁ : Λ (R y) = 0 := DFunLike.congr_fun hΛR y
    have h₂ : D (V s) = 0 := DFunLike.congr_fun hDV s
    have h₃ : Λ (V s) = s := DFunLike.congr_fun hΛV s
    change (D (R y + V s), Λ (R y + V s)) = (y,s)
    simp only [map_add, h₀, h₁, h₂, h₃, add_zero, zero_add]
  have hLeft : LeftInverse B A := by
    intro x
    apply sub_eq_zero.mp
    have h := hRight (A x)
    change (D (B (A x)), Λ (B (A x))) = (D x, Λ x) at h
    have h₀ : D (B (A x)) = D x := congrArg Prod.fst h
    have h₁ : Λ (B (A x)) = Λ x := congrArg Prod.snd h
    apply hZero
    · rw [map_sub]
      exact sub_eq_zero.mpr h₀
    · rw [map_sub]
      exact sub_eq_zero.mpr h₁
  have hInv : A.IsInvertible :=
    ⟨ContinuousLinearEquiv.equivOfInverse A B hLeft hRight, rfl⟩
  refine ⟨R,hDR,hRange,hSlice,hInv,hRank.trans hTarget,hR.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hV (ContinuousLinearMap.opNorm_nonneg Λ)))
    (ContinuousLinearMap.opNorm_nonneg Q)

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

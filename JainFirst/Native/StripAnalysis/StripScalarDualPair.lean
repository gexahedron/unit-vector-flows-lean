module

public import JainFirst.Native.StripAnalysis.StripScalarAdjointModes
public import TauCeti.Analysis.Fredholm.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The conjugate-exponent annihilator and the actual scalar strip cokernel. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ComplexConjugate ENNReal RealInnerProductSpace

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "pDual" => ENNReal.ofReal (4 / 3)
local notation "Target" => StripLp (E := ℂ) 4
local notation "DualLp" => Lp ℂ pDual μStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ pDual) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
local instance : (pDual).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  norm_num

private def conjugateStripLp : DualLp →L[ℝ] DualLp :=
  Complex.conjCLE.toContinuousLinearMap.compLpL pDual μStrip

private theorem conjugateStripLp_ae (η : DualLp) :
    conjugateStripLp η =ᵐ[μStrip] fun z ↦ conj (η z) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL η

/-- The actual real duality of the complex equation target. -/
def scalarStripDualPair : DualLp →ₗ[ℝ] (Target →L[ℝ] ℝ) where
  toFun η := Complex.reCLM.comp
    ((Lp.toDual ℂ μStrip pDual 4 (conjugateStripLp η)).restrictScalars ℝ)
  map_add' η θ := by
    ext g
    change (Lp.toDual ℂ μStrip pDual 4 (conjugateStripLp (η + θ)) g).re =
      (Lp.toDual ℂ μStrip pDual 4 (conjugateStripLp η) g).re +
      (Lp.toDual ℂ μStrip pDual 4 (conjugateStripLp θ) g).re
    simp only [map_add, add_apply, Complex.add_re]
  map_smul' a η := by
    ext g
    change (Lp.toDual ℂ μStrip pDual 4 (conjugateStripLp (a • η)) g).re =
      a * (Lp.toDual ℂ μStrip pDual 4 (conjugateStripLp η) g).re
    rw [map_smul]
    have he : a • conjugateStripLp η = (a : ℂ) • conjugateStripLp η := rfl
    rw [he, map_smul, smul_apply]
    simp [Complex.mul_re]

theorem scalarStripDualPair_apply (η : DualLp) (g : Target) :
    scalarStripDualPair η g = ∫ z, ⟪η z, g z⟫ ∂μStrip := by
  change (Lp.toDual ℂ μStrip pDual 4 (conjugateStripLp η) g).re = _
  rw [Lp.toDual_apply]
  have hi : Integrable (fun z : Point ↦ conjugateStripLp η z * g z) μStrip :=
    (Lp.memLp (conjugateStripLp η)).integrable_mul (Lp.memLp g)
  have hr : (∫ z, conjugateStripLp η z * g z ∂μStrip).re =
      ∫ z, (conjugateStripLp η z * g z).re ∂μStrip := (integral_re hi).symm
  rw [hr]
  apply integral_congr_ae
  filter_upwards [conjugateStripLp_ae η] with z hz
  rw [hz, real_inner_eq_re_inner ℂ, RCLike.inner_apply']
  rfl

theorem scalarStripDualPair_injective : Injective scalarStripDualPair := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro η hη
  have h0 : scalarStripDualPair η = 0 := LinearMap.mem_ker.mp hη
  have hRe (g : Target) : (Lp.toDual ℂ μStrip pDual 4 (conjugateStripLp η) g).re = 0 :=
    DFunLike.congr_fun h0 g
  let H := Lp.toDual ℂ μStrip pDual 4
  have hH : H (conjugateStripLp η) = 0 := by
    ext g
    apply Complex.ext
    · exact hRe g
    · have h := hRe (I • g)
      rw [map_smul, smul_eq_mul, Complex.mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, neg_eq_zero] at h
      exact h
  have he : conjugateStripLp η = 0 := H.injective (by rw [hH, map_zero])
  apply Lp.ext
  filter_upwards [conjugateStripLp_ae η, Lp.coeFn_zero ℂ pDual μStrip] with z hz hZero
  rw [he, hZero] at hz
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp hz.symm |>.trans hZero.symm

/-- The actual (L^{4/3}) annihilator of the scalar operator range. -/
def scalarStripDualAnnihilator (c : ℝ →ᵇ ℝ) (δ : ℝ) : Submodule ℝ DualLp where
  carrier := {η | ∀ x : StripW1p δ scalarStripRealPlanes 4,
    scalarStripDualPair η (scalarStripOperator c δ 4 x) = 0}
  zero_mem' := fun x ↦ by rw [map_zero, zero_apply]
  add_mem' := fun h₁ h₂ x ↦ by rw [map_add, add_apply, h₁ x, h₂ x, add_zero]
  smul_mem' := fun a η h x ↦ by rw [map_smul, smul_apply, h x, smul_zero]

theorem mem_scalarStripDualAnnihilator (c : ℝ →ᵇ ℝ) (δ : ℝ) (η : DualLp) :
    η ∈ scalarStripDualAnnihilator c δ ↔
      ∀ x : StripW1p δ scalarStripRealPlanes 4, (∫ z, ⟪η z, scalarStripOperator c δ 4 x z⟫ ∂μStrip) = 0 := by
  change (∀ x, scalarStripDualPair η (scalarStripOperator c δ 4 x) = 0) ↔ _
  simp_rw [scalarStripDualPair_apply]

/-- The actual continuous annihilator accounts for the full quotient
dimension of the completed scalar operator when it has closed Fredholm range. -/
theorem finrank_coker_eq_dualAnnihilator (c : ℝ →ᵇ ℝ) (δ : ℝ)
    (hFred : (scalarStripOperator c δ 4).IsFredholm) :
    Module.finrank ℝ (Target ⧸ (scalarStripOperator c δ 4).range) =
      Module.finrank ℝ (scalarStripDualAnnihilator c δ) := by
  let D := scalarStripOperator c δ 4
  let S := D.range
  let U := scalarStripDualAnnihilator c δ
  let : FiniteDimensional ℝ (Target ⧸ S) := hFred.finite_coker
  let : IsClosed (S : Set Target) := hFred.isClosed_range
  let A : U →ₗ[ℝ] S.dualAnnihilator :=
    ((ContinuousLinearMap.coeLM ℝ : (Target →L[ℝ] ℝ) →ₗ[ℝ] Module.Dual ℝ Target).comp
      (scalarStripDualPair.comp U.subtype)).codRestrict S.dualAnnihilator (fun η ↦ by
        apply (S.mem_dualAnnihilator _).2
        intro g hg
        obtain ⟨x, rfl⟩ := hg
        exact η.property x)
  have hInj : Injective A := by
    intro η θ he
    apply Subtype.ext
    apply scalarStripDualPair_injective
    ext x
    exact congrArg (fun f : S.dualAnnihilator ↦ f.val x) he
  have hSurj : Surjective A := by
    intro φ
    let ψ := (S.dualQuotEquivDualAnnihilator.symm φ).toContinuousLinearMap
    let Λ := ψ.comp S.mkQL
    have hΛ (g : Target) : Λ g = φ.val g := S.dualQuotEquivDualAnnihilator_symm_apply_mk φ g
    obtain ⟨η, hη⟩ := JainFirst.Native.Slice.Block.exists_dualLp_realInner_representation
      (q := pDual) (by norm_num) (by norm_num) Λ
    have hU : η ∈ U := (mem_scalarStripDualAnnihilator c δ η).2 fun x ↦
      (hη (D x)).symm.trans ((hΛ (D x)).trans ((S.mem_dualAnnihilator _).1 φ.property (D x) ⟨x, rfl⟩))
    refine ⟨⟨η, hU⟩, ?_⟩
    apply Subtype.ext
    ext x
    change scalarStripDualPair η x = φ.val x
    rw [scalarStripDualPair_apply, ← hη x, hΛ]
  have hDim : Module.finrank ℝ U = Module.finrank ℝ (Module.Dual ℝ (Target ⧸ S)) :=
    ((LinearEquiv.ofBijective A ⟨hInj, hSurj⟩).trans S.dualQuotEquivDualAnnihilator.symm).finrank_eq
  exact (hDim.trans (Subspace.dual_finrank_eq)).symm

end JainFirst.Native.StripAnalysis


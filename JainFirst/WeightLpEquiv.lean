module

public import TauCeti.MeasureTheory.Function.LpSeminorm.WithDensity
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.RCLike.Basic

/-! Moving the scalar norm weight from the measure to a finite-exponent field. -/

public noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

variable {K V X : Type*} [RCLike K] [NormedAddCommGroup V] [NormedSpace K V]
  [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} {w : X → K}

private abbrev weightedMeasure (μ : Measure X) (p : ℝ≥0∞) (w : X → K) :=
  μ.withDensity (fun z ↦ ‖w z‖ₑ ^ p.toReal)

private theorem ac_weightedMeasure (hw : AEStronglyMeasurable w μ)
    (h₀ : ∀ᵐ z ∂μ, w z ≠ 0) : μ ≪ weightedMeasure μ p w := by
  apply withDensity_absolutelyContinuous' (hw.eNorm.pow_const _)
  filter_upwards [h₀] with z hz
  change ‖w z‖ₑ ^ p.toReal ≠ 0
  intro he
  rcases ENNReal.rpow_eq_zero_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
  · exact hz (eNorm_eq_zero.mp h)
  · exact eNorm_ne_top h

private theorem memLp_weightedMeasure_smul (hp : p ≠ ∞)
    (hw : AEStronglyMeasurable w μ) (h₀ : ∀ᵐ z ∂μ, w z ≠ 0)
    (u : Lp V p (weightedMeasure μ p w)) :
    MemLp (fun z ↦ w z • u z) p μ := by
  have hu := (Lp.aestronglyMeasurable u).mono_ac (ac_weightedMeasure (p := p) hw h₀)
  rw [memLp_iff, show (fun z ↦ w z • u z) = w • (u : X → V) from rfl,
    eLpNorm_smul_eq_eLpNorm_withDensity hw hu hp]
  exact Lp.eLpNorm_lt_top u

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

private theorem memLp_weightedMeasure_inv_smul (hp : p ≠ ∞)
    (hw : AEStronglyMeasurable w μ) (h₀ : ∀ᵐ z ∂μ, w z ≠ 0) (u : Lp V p μ) :
    MemLp (fun z ↦ (w z)⁻¹ • u z) p (weightedMeasure μ p w) := by
  have hu := hw.aemeasurable.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)
  rw [memLp_iff]
  change eLpNorm (w⁻¹ • (u : X → V)) p (weightedMeasure μ p w) < ∞
  rw [← eLpNorm_smul_eq_eLpNorm_withDensity hw hu hp]
  refine (eLpNorm_congr_ae ?_).trans_lt (Lp.eLpNorm_lt_top u)
  filter_upwards [h₀] with z hz
  change w z • ((w z)⁻¹ • u z) = u z
  rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

variable [Fact (1 ≤ p)]

/-- If a scalar field is nonzero almost everywhere, multiplication by it is a linear
isometric equivalence from the corresponding change of measure back to the original
finite-exponent Lᵖ space. -/
def weightLpEquiv (hp : p ≠ ∞) (hw : AEStronglyMeasurable w μ)
    (h₀ : ∀ᵐ z ∂μ, w z ≠ 0) :
    Lp V p (μ.withDensity (fun z ↦ ‖w z‖ₑ ^ p.toReal)) ≃ₗᵢ[K] Lp V p μ where
  toFun u := (memLp_weightedMeasure_smul hp hw h₀ u).toLp _
  invFun u := (memLp_weightedMeasure_inv_smul hp hw h₀ u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(Lp.coeFn_add u v).filter_mono (ac_weightedMeasure hw h₀).ae_le]
      with z hz
    rw [hz, Pi.add_apply, smul_add, Pi.add_apply]
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(Lp.coeFn_smul c u).filter_mono (ac_weightedMeasure hw h₀).ae_le]
      with z hz
    rw [hz, Pi.smul_apply, Pi.smul_apply, smul_comm]
  left_inv u := by
    let v := (memLp_weightedMeasure_smul hp hw h₀ u).toLp _
    have hv := (memLp_weightedMeasure_smul hp hw h₀ u).coeFn_toLp
    have hac := withDensity_absolutelyContinuous μ (fun z ↦ ‖w z‖ₑ ^ p.toReal)
    refine Lp.ext ?_
    filter_upwards [(memLp_weightedMeasure_inv_smul hp hw h₀ v).coeFn_toLp,
      hv.filter_mono hac.ae_le, h₀.filter_mono hac.ae_le] with z h₁ h₂ hz
    rw [h₁, h₂, smul_smul, inv_mul_cancel₀ hz, one_smul]
  right_inv u := by
    let v := (memLp_weightedMeasure_inv_smul hp hw h₀ u).toLp _
    have hv := (memLp_weightedMeasure_inv_smul hp hw h₀ u).coeFn_toLp
    refine Lp.ext ?_
    filter_upwards [(memLp_weightedMeasure_smul hp hw h₀ v).coeFn_toLp,
      hv.filter_mono (ac_weightedMeasure hw h₀).ae_le, h₀] with z h₁ h₂ hz
    rw [h₁, h₂, smul_smul, mul_inv_cancel₀ hz, one_smul]
  norm_map' u := (Lp.norm_toLp _ (memLp_weightedMeasure_smul hp hw h₀ u)).trans <| by
    rw [Lp.norm_def, show (fun z ↦ w z • u z) = w • (u : X → V) from rfl,
      eLpNorm_smul_eq_eLpNorm_withDensity hw
        ((Lp.aestronglyMeasurable u).mono_ac (ac_weightedMeasure hw h₀)) hp]

theorem weightLpEquiv_ae (hp : p ≠ ∞) (hw : AEStronglyMeasurable w μ)
    (h₀ : ∀ᵐ z ∂μ, w z ≠ 0)
    (u : Lp V p (μ.withDensity (fun z ↦ ‖w z‖ₑ ^ p.toReal))) :
    weightLpEquiv hp hw h₀ u =ᵐ[μ] fun z ↦ w z • u z := by
  unfold weightLpEquiv
  exact (memLp_weightedMeasure_smul hp hw h₀ u).coeFn_toLp

theorem weightLpEquiv_symm_ae (hp : p ≠ ∞) (hw : AEStronglyMeasurable w μ)
    (h₀ : ∀ᵐ z ∂μ, w z ≠ 0) (u : Lp V p μ) :
    (weightLpEquiv hp hw h₀).symm u =ᵐ[μ] fun z ↦ (w z)⁻¹ • u z := by
  unfold weightLpEquiv
  exact (memLp_weightedMeasure_inv_smul hp hw h₀ u).coeFn_toLp.filter_mono
    (ac_weightedMeasure hw h₀).ae_le

end JainFirst

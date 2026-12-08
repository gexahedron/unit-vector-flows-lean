module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalSource

/-! Read the actual completed conformal source jets with the literal
density a⁻². The encoded source norm is exactly the norm of the
actual value and the two physical first derivative slots for this
measure, not a comparison with the unscaled norm. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open JainFirst.Simplification13 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict JainFirst.Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply the density isometry to all three actual slots at once. -/
def faceConformalMeasuredJetReadback (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    FaceConformalW1p upper node ε δ planes →ₗᵢ[ℝ]
      Lp (E × E × E) 4 (faceConformalMeasure upper node ε) where
  toLinearMap :=
    (faceConformalLpIsometry upper node hε).symm.toLinearEquiv.toLinearMap.comp
      (FaceConformalW1p upper node ε δ planes).subtype
  norm_map' d := by
    change ‖(faceConformalLpIsometry upper node hε).symm d.val‖ = ‖d.val‖
    exact (faceConformalLpIsometry upper node hε).symm.norm_map d.val

/-- The encoded and measured source spaces agree on the actual value
and both actual derivative slots. -/
theorem faceConformalMeasuredJetReadback_ae (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) (v : StripW1p δ planes 4) :
    ((faceConformalMeasuredJetReadback upper node hε δ planes
        (faceConformalSourceEquiv upper node hε δ planes v)) : Point → E × E × E)
      =ᵐ[faceConformalMeasure upper node ε] fun z ↦
        ((v.val z).1, faceSourceFactor upper node ε z • (v.val z).2.1,
          faceSourceFactor upper node ε z • (v.val z).2.2) := by
  let u := (faceConformalSourceEquiv upper node hε δ planes v).val
  have hc : faceConformalMeasure upper node ε ≪ ν := withDensity_absolutelyContinuous _ _
  have hw : AEStronglyMeasurable (faceMeasureRoot upper node ε) ν :=
    ((faceSqrtFactor_continuous upper node hε).inv₀
      (fun z ↦ (faceSqrtFactor_pos upper node hε z).ne')).aestronglyMeasurable
  have h₀ : ∀ᵐ z ∂ν, faceMeasureRoot upper node ε z ≠ 0 :=
    Eventually.of_forall fun z ↦ inv_ne_zero (faceSqrtFactor_pos upper node hε z).ne'
  have hm : (faceConformalLpIsometry upper node hε).symm u
      =ᵐ[faceConformalMeasure upper node ε] fun z ↦ (faceMeasureRoot upper node ε z)⁻¹ • u z :=
    (weightLpEquiv_symm_ae (K := ℝ) (V := E × E × E) (μ := ν) (p := 4)
      (w := faceMeasureRoot upper node ε) (by norm_num) hw h₀ u).filter_mono hc.ae_le
  have hu := (faceConformalSourceEquiv_ae upper node hε δ planes v).filter_mono hc.ae_le
  filter_upwards [hm,hu] with z hz₁ hz₂
  change ((faceConformalLpIsometry upper node hε).symm u) z = _
  rw [hz₁, show u z = faceJetDiagonal (faceSqrtFactor upper node ε z) (v.val z) from hz₂,
    faceJetDiagonal_apply]
  let a := faceSourceFactor upper node ε z
  let k := faceSqrtFactor upper node ε z
  have hk : 0 < k := faceSqrtFactor_pos upper node hε z
  have hka : k * k = a := by
    rw [← pow_two]
    exact Real.sq_sqrt (faceSourceFactor_pos upper node hε z).le
  change (k⁻¹)⁻¹ • (k⁻¹ • (v.val z).1, k • (v.val z).2.1, k • (v.val z).2.2) = _
  simp only [inv_inv, Prod.smul_mk, smul_smul, mul_inv_cancel₀ hk.ne', one_smul, hka, a]

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.faceConformalMeasuredJetReadback_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.faceConformalMeasuredJetReadback_ae

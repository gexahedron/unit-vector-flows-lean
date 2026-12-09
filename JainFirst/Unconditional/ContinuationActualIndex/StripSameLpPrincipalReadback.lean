module

public import JainFirst.Native.StripAnalysis.CRCoefficientCore

/-! Change only the principal readback of the original completed strip symbol. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option Elab.async false

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same essentially bounded native symbol has the new principal readback
on the actual open strip, with its longitudinal and zeroth slots unchanged. -/
theorem stripCRJetCoefficient_sameLp_principal_readback
    (M : Lp ((E × E × E) →L[ℝ] E) ∞ ν)
    (N : Point → (E →L[ℝ] E) × (E →L[ℝ] E)) (Jp : Point → E →L[ℝ] E)
    (hM : ∀ᵐ z ∂ν, ∀ j : E × E × E, M z j = j.2.1 + (N z).1 j.2.2 + (N z).2 j.1)
    (hP : EqOn (fun z ↦ (N z).1) Jp Floer.closedStrip) :
    ∀ᵐ z ∂ν, ∀ j : E × E × E, M z j = j.2.1 + Jp z j.2.2 + (N z).2 j.1 := by
  filter_upwards [hM, Floer.openStrip_ae] with z hz ho
  intro j
  have hJz : (N z).1 = Jp z := hP (Ioo_subset_Icc_self ho)
  simpa only [hJz] using hz j

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.stripCRJetCoefficient_sameLp_principal_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripCRJetCoefficient_sameLp_principal_readback

end JainFirst.Unconditional.ContinuationActualIndex

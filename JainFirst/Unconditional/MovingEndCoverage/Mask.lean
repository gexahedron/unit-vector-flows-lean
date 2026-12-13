module

public import JainFirst.Unconditional.MovingEndCoverage.Jet
import all JainFirst.NativeInterface.V2.StripSpaces

/-! The member increment need only enter the pointwise symbol on its fixed slab. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Topology

namespace JainFirst.Unconditional.MovingEndCoverage

open NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "Full" => ((E × ℝ) × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


open scoped Classical

def restrictIncrement (R : ℝ) (z : Point) (σ : ℝ) : ℝ :=
  if z ∈ slab R then σ else 0

def mask (R : ℝ) (z : Point) (v : E × ℝ) : E × ℝ :=
  (v.1, restrictIncrement R z v.2)

omit [NormedSpace ℝ E] in
theorem mask_norm (R : ℝ) (z : Point) (v : E × ℝ) : ‖mask R z v‖ ≤ ‖v‖ := by
  by_cases h : z ∈ slab R
  · simp only [mask,restrictIncrement,ite_eq_left h,Prod.mk.eta,le_refl]
  · simp only [mask,restrictIncrement,ite_eq_right h,Prod.norm_def,norm_zero]
    exact max_le_max le_rfl (norm_nonneg _)

omit [NormedSpace ℝ E] in
theorem mask_sub (R : ℝ) (z : Point) (v w : E × ℝ) :
    ‖mask R z v - mask R z w‖ ≤ ‖v-w‖ := by
  have he : mask R z v - mask R z w = mask R z (v-w) := by
    by_cases h : z ∈ slab R <;> simp [mask,restrictIncrement,h]
    rfl
  rw [he]
  exact mask_norm R z _

theorem localizedJet_smooth {δ R : ℝ} {P : Bool → ℝ → Submodule ℝ E}
    {x : StripW1p δ P 4} {ξ : Point → E} (h : (x.val : Point → Jet) =ᵐ[ν] stripJet δ ξ) (σ : ℝ) :
    localizedJet δ R P (x,σ) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
      (mask R z (ξ z,σ),fderivWithin ℝ ξ Floer.closedStrip z (1,0),
        fderivWithin ℝ ξ Floer.closedStrip z (0,1)) := by
  filter_upwards [jointJet_ae δ R x.val σ,h] with z hj hx
  change jointJet δ R (x.val,σ) z = _
  rw [hj,hx]
  by_cases hz : z ∈ slab R <;>
    simp [mask,restrictIncrement,stripJet,incrementField,hz,smul_eq_mul,mul_comm]

end JainFirst.Unconditional.MovingEndCoverage

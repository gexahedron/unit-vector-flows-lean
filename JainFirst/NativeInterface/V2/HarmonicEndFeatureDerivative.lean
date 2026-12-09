module

public import JainFirst.NativeInterface.PolygonFeatureFirstJet
public import JainFirst.NativeInterface.V2.HarmonicTransportedEndFrame
import all JainFirst.NativeInterface.PolygonFeatureFirstJet
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.Floer.UnaryStripPerturbations

/-! The native bounded feature jet bounds the full Cartesian derivative
in each selected strip-like end, including both horizontal edges. -/

public noncomputable section

open Function Set
open scoped BoundedContinuousFunction ContDiff

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "R" => harmonicAffineEndRadii d₀.val hn

/-- Both ordinary strip directions and both edges use the same native
reference feature jets. The bound reads the original completion data. -/
theorem norm_fderivWithin_harmonicEnd_feature_le {f : ℂ → Z}
    (hf : ContDiffOn ℝ 1 f d₀.val.surface)
    (b : d₀.val.surface →ᵇ (Z × (Z × Z)))
    (hb : ∀ z : d₀.val.surface, b z = polygonFeatureFirstJet d₀.val (S) f z.val)
    (i : Fin (n+1)) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i=0))) :
    ‖fderivWithin ℝ (f ∘ ((R).chart i).toFun) (endHalfStrip (decide (i=0))) q‖ ≤ 2 * ‖b‖ := by
  let e := ((R).chart i).toFun
  let U := endHalfStrip (decide (i=0))
  let w : d₀.val.surface := ⟨e q,((R).chart i).mapsTo_surface hq⟩
  let D := fderivWithin ℝ f d₀.val.surface w.val
  have hd := fderivWithin_comp q ((hf _ w.property).differentiableWithinAt (by norm_num))
    ((((R).chart i).smooth q hq).differentiableWithinAt (by simp))
    ((R).chart i).mapsTo_surface (UnaryStrip.uniqueDiffOn_endHalfStrip _ q hq)
  have hSlot : (b w).2 = (D ((S).first w.val), D ((S).second w.val)) :=
    congrArg Prod.snd (hb w)
  have h₁ : ‖D ((S).first w.val)‖ ≤ ‖b‖ := by
    have h : (b w).2.1 = D ((S).first w.val) := congrArg Prod.fst hSlot
    rw [← h]
    exact ((norm_fst_le (b w).2).trans (norm_snd_le (b w))).trans (b.norm_coe_le_norm w)
  have h₂ : ‖D ((S).second w.val)‖ ≤ ‖b‖ := by
    have h : (b w).2.2 = D ((S).second w.val) := congrArg Prod.snd hSlot
    rw [← h]
    exact ((norm_snd_le (b w).2).trans (norm_snd_le (b w))).trans (b.norm_coe_le_norm w)
  have hFrame := harmonicSobolevSourceFrame_on_chart hn d₀ δ i hq
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (norm_nonneg _))
  intro v
  change ‖fderivWithin ℝ (f ∘ e) U q v‖ ≤ 2 * ‖b‖ * ‖v‖
  rw [hd,ContinuousLinearMap.comp_apply,← hFrame,SobolevData.sourceFrame_apply]
  change ‖D (v.1 • (S).first w.val + v.2 • (S).second w.val)‖ ≤ _
  rw [map_add,map_smul,map_smul]
  calc
    _ ≤ ‖v.1 • D ((S).first w.val)‖ + ‖v.2 • D ((S).second w.val)‖ := norm_add_le _ _
    _ ≤ ‖v‖ * ‖b‖ + ‖v‖ * ‖b‖ := by
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_mul (norm_fst_le v) h₁ (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (norm_snd_le v) h₂ (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

end JainFirst.NativeInterface.V2

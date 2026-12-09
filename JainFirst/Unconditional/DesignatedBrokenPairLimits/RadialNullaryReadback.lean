module

public import JainFirst.Unconditional.Extraction.UnaryStability
public import JainFirst.Floer.SinglePuncturePairStructures
import all JainFirst.Floer.StableEndHamiltonians
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripFullChart

/-! The literal cut-off of each actual one-ended polygon changes along
the same extended strip coordinate that reads its exact end time. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer UnaryStrip Floer.StableEndHamiltonians JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

/-- The actual single output's time expressed in the physical disc. -/
def nullaryRadialTime (d : PolygonDomain 0) (z : ℂ) : ℝ :=
  1 - unaryTime canonicalDomain (z / (-d.puncture 0))

/-- The actual stable-end cutoff expressed with its original radius. -/
def nullaryRadialBump {d : PolygonDomain 0} (C : RadialEnds d) (z : ℂ) : ℝ :=
  (⟨2,3,by norm_num,by norm_num⟩ : ContDiffBump (0 : ℂ))
    (C.radius⁻¹ • (z - d.puncture 0))

private theorem nullaryRadialTime_eq (d : PolygonDomain 0) :
    nullaryRadialTime d = StableEndHamiltonians.endTime d 0 := by
  funext z
  rw [nullaryRadialTime,StableEndHamiltonians.endTime,
    ite_eq_left (show (0 : Fin 1) = 0 from rfl),StableEndHamiltonians.rotation_apply]

private theorem nullaryRadialBump_eq {d : PolygonDomain 0} (C : RadialEnds d) :
    nullaryRadialBump C = StableEndHamiltonians.endBump (d.puncture 0) C.radius := rfl

private theorem nullaryRadialMap_eq (d : PolygonDomain 0) (a : ℝ) :
    radialEndMap d 0 a = fun p : ℝ × ℝ ↦ -d.puncture 0 * fullStripChart (-p.1+a,1-p.2) := by
  funext p
  rw [radialEndMap,ite_eq_left (show (0 : Fin 1) = 0 from rfl)]

private theorem reflected_width_mem {p : ℝ × ℝ} (hp : p ∈ closedStrip) (a : ℝ) :
    (-p.1+a,1-p.2) ∈ closedStrip :=
  ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩

/-- The actual nullary radial chart is ambient smooth and carries the
closed-strip time, also beyond its selected end cutoff. -/
theorem nullary_radial_time_and_smooth (d : PolygonDomain 0) (a : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    nullaryRadialTime d (radialEndMap d 0 a p) = p.2 ∧
      ContDiffAt ℝ ∞ (radialEndMap d 0 a) p := by
  have hrot (z : ℂ) : (-d.puncture 0 * z) / (-d.puncture 0) = z := by
    rw [mul_comm,mul_div_cancel_right₀ _ (neg_ne_zero.mpr (StableEndHamiltonians.puncture_ne_zero d 0))]
  constructor
  · simp only [nullaryRadialTime,nullaryRadialMap_eq,hrot]
    rw [canonicalTime_fullStripChart (reflected_width_mem hp a)]
    ring
  · have hθ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ (-p.1+a,1-p.2)) p := by fun_prop
    have hψ : ContDiffAt ℝ ∞ fullStripChart (-p.1+a,1-p.2) :=
      fullStripChart_contDiffAt (reflected_width_mem hp a)
    have hψθ := hψ.comp p hθ
    rw [nullaryRadialMap_eq]
    exact contDiffAt_const.mul hψθ

/-- Finite interior positions of this chart are literal interior points
of the same physical nullary disc. -/
theorem nullary_radialInterior (d : PolygonDomain 0) (a : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ openStrip) : radialEndMap d 0 a p ∈ openDisc := by
  have hW : (-p.1+a,1-p.2) ∈ openStrip :=
    ⟨sub_pos.mpr hp.2,sub_lt_self _ hp.1⟩
  have hz : fullStripChart (-p.1+a,1-p.2) ∈ openDisc := by
    rw [← shiftedZero_eq_full]
    exact shiftedStripChart_interior 0 hW
  rw [nullaryRadialMap_eq]
  simp only [openDisc,mem_ball,dist_zero_right] at hz ⊢
  rwa [norm_mul,norm_neg,StableEndHamiltonians.norm_puncture,one_mul]

/-- The true radial bump is one on the actual truncated end and zero
far on the *same* extended transverse-midpoint line. -/
theorem nullary_radial_cutoff_changes
    {d : PolygonDomain 0} (C : RadialEnds d) :
    nullaryRadialBump C (radialEndMap d 0 C.cutoff (0,1/2)) = 1 ∧
      ∃ s : ℝ,nullaryRadialBump C (radialEndMap d 0 C.cutoff (s,1/2)) = 0 := by
  have h0 : ((0 : ℝ),(1/2 : ℝ)) ∈ endHalfStrip (decide ((0 : Fin 1) = 0)) := by
    norm_num [endHalfStrip]
  have hClose := C.image_close 0 _ h0
  rw [C.map_eq] at hClose
  rw [nullaryRadialBump_eq C]
  refine ⟨endBump_one C.radius_pos hClose,?_⟩
  obtain ⟨ℓ,hℓ⟩ := exists_gt (3*C.radius/(2-3*C.radius))
  have hℓpos : 0 < ℓ := (div_pos (mul_pos (by norm_num) C.radius_pos) (sub_pos.mpr C.radius_lt)).trans hℓ
  have hℓ₁ : 0 < ℓ+1 := by positivity
  let s := C.cutoff + Real.log ℓ / Real.pi
  have hexp : Real.exp (-Real.pi * (-s+C.cutoff)) = ℓ := by
    rw [show -Real.pi * (-s+C.cutoff) = Real.log ℓ by
      dsimp [s]
      field_simp [Real.pi_ne_zero]; ring,Real.exp_log hℓpos]
  have hExp : stripExp (-s+C.cutoff) (1/2) = (ℓ : ℂ)*I := by
    simpa only [zero_add,hexp,stripExp_zero_half] using stripExp_add 0 (-s+C.cutoff) (1/2)
  have hCayley : fullStripChart (-s+C.cutoff,1-1/2) = (((ℓ-1)/(ℓ+1) : ℝ) : ℂ) := by
    rw [show (1 : ℝ)-1/2 = 1/2 by norm_num,fullStripChart,toDisc,hExp,
      show (ℓ : ℂ)*I-I = ((ℓ : ℂ)-1)*I by ring,
      show (ℓ : ℂ)*I+I = ((ℓ : ℂ)+1)*I by ring,mul_div_mul_right _ _ I_ne_zero]
    push_cast; rfl
  have hVal : (ℓ-1)/(ℓ+1)+1 = 2*ℓ/(ℓ+1) := by
    field_simp [hℓ₁.ne']; ring
  have hdist : dist (radialEndMap d 0 C.cutoff (s,1/2)) (d.puncture 0) = 2*ℓ/(ℓ+1) := by
    rw [nullaryRadialMap_eq]
    change dist (-d.puncture 0 * fullStripChart (-s+C.cutoff,1-1/2)) (d.puncture 0) = _
    rw [hCayley,dist_eq_norm]
    rw [show -d.puncture 0 * (((ℓ-1)/(ℓ+1) : ℝ) : ℂ) - d.puncture 0 =
      -((2*ℓ/(ℓ+1) : ℝ) : ℂ) * d.puncture 0 by
        rw [← hVal]
        push_cast
        ring]
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity),StableEndHamiltonians.norm_puncture,mul_one]
  refine ⟨s,endBump_zero C.radius_pos ?_⟩
  rw [hdist,le_div_iff₀ hℓ₁]
  have H := (div_lt_iff₀ (sub_pos.mpr C.radius_lt)).mp hℓ
  nlinarith

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.nullary_radial_time_and_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.nullary_radial_time_and_smooth

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.nullary_radialInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.nullary_radialInterior

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.nullary_radial_cutoff_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.nullary_radial_cutoff_changes

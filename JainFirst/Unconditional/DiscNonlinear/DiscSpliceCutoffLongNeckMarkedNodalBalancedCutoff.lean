module

public import JainFirst.Unconditional.DiscNonlinear.Scale
public import JainFirst.Native.NativeDiscFacePreglueDomainEstimates
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact scalar multiplier
on the genuine signed marked band, separate from the original insertion
cutoff and from the two complementary splice cutoffs. -/

@[expose] public noncomputable section

open Complex Function Metric Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeDiscFacePreglue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => ℝ × ℝ

/-- The literal interior point with oriented coordinate i sqrt ε. -/
def markedNodalBalancedPoint (side : Bool) (node ε : ℝ) : Point :=
  (node, if side then 1 - Real.sqrt ε else Real.sqrt ε)

theorem sideCoordinate_markedNodalBalancedPoint (side : Bool) (node ε : ℝ) :
    sideCoordinate side node (markedNodalBalancedPoint side node ε) =
      (Real.sqrt ε : ℂ) * Complex.I := by
  cases side <;> simp [markedNodalBalancedPoint,sideCoordinate]

/-- Original regularized side radius with a new localized scalar
plateau. The original insertionCutoff and discCoordinate do not change. -/
def markedNodalBalancedCutoff (side : Bool) (node ε : ℝ) (p : Point) : ℝ :=
  let q := Real.sqrt ε
  let ρ := radialRadius ε (sideCoordinate side node p)
  Real.smoothTransition ((ρ - q/2) / (q/4)) *
    (1 - Real.smoothTransition ((ρ - 3*q/2) / (q/2)))

private theorem abs_markedSideTime_le_signedRadius (side : Bool) (node : ℝ) (p : Point) :
    |p.2 - sideTime side| ≤ ‖sideCoordinate side node p‖ := by
  have h := Complex.abs_im_le_norm (sideCoordinate side node p)
  rw [sideCoordinate_im] at h
  cases side <;> simpa [sideTime,abs_sub_comm] using h

/-- Properties at the same positive scale and original signed chart.
The whole plateau includes portions of each actual arm, including points
on the attaching edge; the support misses the opposite edge and the
physical disc-core (-1) point. No seam or reader is chosen. -/
theorem markedNodalBalancedCutoff_spec (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {rTail : ℝ} (hrTail : rTail ≤ 1 / 8) (hSmall : 8 * Real.sqrt ε < rTail) :
    let q := Real.sqrt ε
    let ρ (p : Point) := radialRadius ε (sideCoordinate side node p)
    let κ := markedNodalBalancedCutoff side node ε
    ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
    (∀ p, 0 ≤ κ p ∧ κ p ≤ 1) ∧
    markedNodalBalancedPoint side node ε ∈ Floer.openStrip ∧
    κ (markedNodalBalancedPoint side node ε) = 1 ∧
    (∀ p ∈ tsupport κ, p ∈ Floer.closedStrip →
      ‖sideCoordinate side node p‖ < 1 / 8 ∧
      |p.2 - sideTime side| < rTail ∧ ‖discCoordinate side node ε p - 1‖ < rTail) ∧
    (node,sideTime side) ∉ tsupport κ ∧
    (∀ t : ℝ, (t,sideTime (!side)) ∉ tsupport κ) ∧
    ∀ p : Point, 3*q/4 ≤ ρ p → ρ p ≤ 3*q/2 → κ p = 1 := by
  let q := Real.sqrt ε
  let ρ (p : Point) := radialRadius ε (sideCoordinate side node p)
  let κ := markedNodalBalancedCutoff side node ε
  let p₀ := markedNodalBalancedPoint side node ε
  have hq : 0 < q := Real.sqrt_pos.2 hε
  have hq8 : q ≤ 1 / 8 := by
    change 8*q < rTail at hSmall
    linarith
  have hq2 : q ^ 2 = ε := Real.sq_sqrt hε.le
  have hεq : ε ≤ q / 8 := by
    nlinarith only [hq2,mul_nonneg hq.le (sub_nonneg.mpr hq8)]
  have hρ (p : Point) : 0 < ρ p := radialRadius_pos hε _
  have hρs : ContDiff ℝ ∞ ρ :=
    (contDiff_radialRadius hε).comp (sideCoordinate_contDiff side node)
  have hloS : ContDiff ℝ ∞ (fun p ↦ (ρ p - q/2) / (q/4)) := by
    simpa only [div_eq_mul_inv] using (hρs.sub contDiff_const).mul
      (contDiff_const (c := (q/4)⁻¹))
  have hhiS : ContDiff ℝ ∞ (fun p ↦ (ρ p - 3*q/2) / (q/2)) := by
    simpa only [div_eq_mul_inv] using (hρs.sub contDiff_const).mul
      (contDiff_const (c := (q/2)⁻¹))
  have hκS : ContDiff ℝ ∞ κ :=
    (Real.smoothTransition.contDiff.comp hloS).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp hhiS))
  have hlow_zero (p : Point) (hp : ρ p ≤ q/2) : κ p = 0 := by
    change Real.smoothTransition ((ρ p-q/2)/(q/4)) *
      (1-Real.smoothTransition ((ρ p-3*q/2)/(q/2))) = 0
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (by positivity)),zero_mul]
  have hhigh_zero (p : Point) (hp : 2*q ≤ ρ p) : κ p = 0 := by
    change Real.smoothTransition ((ρ p-q/2)/(q/4)) *
      (1-Real.smoothTransition ((ρ p-3*q/2)/(q/2))) = 0
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (half_pos hq)).2 (by linarith)),
      sub_self,mul_zero]
  have hPlateau (p : Point) (hl : 3*q/4 ≤ ρ p) (hu : ρ p ≤ 3*q/2) : κ p = 1 := by
    change Real.smoothTransition ((ρ p-q/2)/(q/4)) *
      (1-Real.smoothTransition ((ρ p-3*q/2)/(q/2))) = 1
    have h₁ : 1 ≤ (ρ p-q/2)/(q/4) := (le_div_iff₀ (by positivity)).2 (by linarith)
    have h₀ : (ρ p-3*q/2)/(q/2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by positivity)
    rw [Real.smoothTransition.one_of_one_le h₁,Real.smoothTransition.zero_of_nonpos h₀,
      sub_zero,mul_one]
  have hκBounds (p : Point) : 0 ≤ κ p ∧ κ p ≤ 1 := by
    let a := Real.smoothTransition ((ρ p-q/2)/(q/4))
    let b := Real.smoothTransition ((ρ p-3*q/2)/(q/2))
    have ha₀ : 0 ≤ a := Real.smoothTransition.nonneg _
    have ha₁ : a ≤ 1 := Real.smoothTransition.le_one _
    have hb₀ : 0 ≤ b := Real.smoothTransition.nonneg _
    have hb₁ : b ≤ 1 := Real.smoothTransition.le_one _
    change 0 ≤ a*(1-b) ∧ a*(1-b) ≤ 1
    refine ⟨mul_nonneg ha₀ (sub_nonneg.mpr hb₁),?_⟩
    exact (mul_le_mul ha₁ (sub_le_self _ hb₀) (sub_nonneg.mpr hb₁) zero_le_one).trans_eq
      (one_mul 1)
  have hSupp : tsupport κ ⊆ {p : Point | q/2 ≤ ρ p ∧ ρ p ≤ 2*q} := by
    apply closure_minimal
    · intro p hp
      exact ⟨le_of_not_gt (fun hl ↦ hp (hlow_zero p hl.le)),
        le_of_not_gt (fun hu ↦ hp (hhigh_zero p hu.le))⟩
    · exact (isClosed_le continuous_const hρs.continuous).inter
        (isClosed_le hρs.continuous continuous_const)
  have hrle (p : Point) : ‖sideCoordinate side node p‖ ≤ ρ p := by
    have hs := radialRadius_sq ε (sideCoordinate side node p)
    exact (sq_le_sq₀ (norm_nonneg _) (hρ p).le).mp (by nlinarith [sq_nonneg ε, hs])
  have hρle (p : Point) : ρ p ≤ ε + ‖sideCoordinate side node p‖ := by
    have hs := radialRadius_sq ε (sideCoordinate side node p)
    exact (sq_le_sq₀ (hρ p).le (add_nonneg hε.le (norm_nonneg _))).mp
      (by nlinarith [mul_nonneg hε.le (norm_nonneg (sideCoordinate side node p)),hs])
  have hBall : tsupport κ ⊆ closedBall (node,sideTime side) (2*q) := by
    intro p hp
    have hR := (hrle p).trans (hSupp hp).2
    rw [Metric.mem_closedBall,dist_eq_norm,Prod.norm_def]
    change max ‖p.1-node‖ ‖p.2-sideTime side‖ ≤ 2*q
    simp only [Real.norm_eq_abs]
    exact max_le ((abs_longitudinal_le_norm_sideCoordinate side node p).trans hR)
      ((abs_markedSideTime_le_signedRadius side node p).trans hR)
  have hκc : HasCompactSupport κ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) isClosed_closure hBall
  have hp₀ : p₀ ∈ Floer.openStrip := by
    have hq1 : q < 1 := by linarith
    cases side
    · change 0 < q ∧ q < 1
      exact ⟨hq,hq1⟩
    · change 0 < 1-q ∧ 1-q < 1
      constructor <;> linarith
  have hpNorm : ‖sideCoordinate side node p₀‖ = q := by
    change ‖sideCoordinate side node (markedNodalBalancedPoint side node ε)‖ = q
    rw [sideCoordinate_markedNodalBalancedPoint,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_I,mul_one,abs_of_pos hq]
  have hOn : κ p₀ = 1 := by
    apply hPlateau
    · have h := hrle p₀
      rw [hpNorm] at h
      linarith
    · have h := hρle p₀
      rw [hpNorm] at h
      linarith
  have hWindow (p : Point) (hp : p ∈ tsupport κ) (hz : p ∈ Floer.closedStrip) :
      ‖sideCoordinate side node p‖ < 1 / 8 ∧
      |p.2 - sideTime side| < rTail ∧ ‖discCoordinate side node ε p - 1‖ < rTail := by
    let z := sideCoordinate side node p
    have hBand := hSupp hp
    have hzlo : q / 4 ≤ ‖z‖ := by
      have h := hρle p
      change ρ p ≤ ε + ‖z‖ at h
      linarith only [h,hBand.1,hεq,hq]
    have hzpos : 0 < ‖z‖ := (by positivity : 0 < q/4).trans_le hzlo
    have hzhi : ‖z‖ ≤ 2*q := (hrle p).trans hBand.2
    have hd : ‖discCoordinate side node ε p - 1‖ ≤ 2*ε / ‖z‖ :=
      cutoffCayley_norm_sub_one_le insertionCutoff insertionCutoff_nonneg
        insertionCutoff_pos_zero hε (sideCoordinate_mem_halfPlane side node hz)
        (norm_pos_iff.mp hzpos) (insertionCutoff_le_one z)
    refine ⟨?_,?_,?_⟩
    · change ‖z‖ < 1 / 8
      linarith only [hzhi,hSmall,hrTail,hq]
    · have h := abs_markedSideTime_le_signedRadius side node p
      change |p.2 - sideTime side| ≤ ‖z‖ at h
      linarith only [h,hzhi,hSmall,hq]
    · have hA : 2*ε / ‖z‖ ≤ 2*ε / (q/4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hzlo
      have hB : 2*ε / (q/4) = 8*q := by
        rw [← hq2]
        field_simp [hq.ne']
        ring
      exact (hd.trans (hA.trans_eq hB)).trans_lt hSmall
  have hCoreOff : (node,sideTime side) ∉ tsupport κ := by
    intro h
    have hz : sideCoordinate side node (node,sideTime side) = 0 := by
      cases side <;> simp [sideCoordinate,sideTime]
    have hρ₀ : ρ (node,sideTime side) = ε := by
      change radialRadius ε (sideCoordinate side node (node,sideTime side)) = ε
      rw [hz]
      simp [radialRadius,Real.sqrt_sq_eq_abs,abs_of_pos hε]
    have hh := (hSupp h).1
    rw [hρ₀] at hh
    linarith
  have hOppOff (t : ℝ) : (t,sideTime (!side)) ∉ tsupport κ := by
    intro h
    have hb := (abs_markedSideTime_le_signedRadius side node (t,sideTime (!side))).trans
      ((hrle _).trans (hSupp h).2)
    have h₁ : |sideTime (!side) - sideTime side| = (1 : ℝ) := by
      cases side <;> norm_num [sideTime]
    change |sideTime (!side) - sideTime side| ≤ 2*q at hb
    rw [h₁] at hb
    linarith
  exact ⟨hκS,hκc,hκBounds,hp₀,hOn,hWindow,hCoreOff,hOppOff,hPlateau⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNodalBalancedCutoff_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNodalBalancedCutoff_spec

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.sideCoordinate_markedNodalBalancedPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.sideCoordinate_markedNodalBalancedPoint

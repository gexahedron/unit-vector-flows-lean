module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedFixedScaleCompletion
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredCentreProfile

/-! The centre offset of the same original face equation is small in its
marked positive-scale completion. The published original centre profile is
used for the identical native row, end weight and fixed attaching node. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue TrineFace DiscResidual

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

/-- The original insertion blend costs at most the inverse fourth root,
not the inverse square root, for scales at most one. -/
theorem markedInsertionWeight_le_quarterInv (side : Bool) (node : ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (p : Point) :
    markedInsertionWeight side node ε p ≤ (Real.sqrt (Real.sqrt ε))⁻¹ := by
  let ζ := sideCoordinate side node p
  let β := insertionCutoff ζ
  let ρ := radialRadius ε ζ
  let q := Real.sqrt ε
  let k := Real.sqrt q
  let w := markedPunctureNeckWeight ε ζ
  have hρ : 0 < ρ := radialRadius_pos hε ζ
  have hq : 0 < q := Real.sqrt_pos.2 hε
  have hk : 0 < k := Real.sqrt_pos.2 hq
  have hq₂ : q ^ 2 = ε := Real.sq_sqrt hε.le
  have hk₂ : k ^ 2 = q := Real.sq_sqrt hq.le
  have hd : 0 < ρ ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg ρ) hε
  have hq₁ : q ≤ 1 := by
    simpa only [q, Real.sqrt_one] using Real.sqrt_le_sqrt hε₁
  have hk₁ : k ≤ 1 := by
    simpa only [k, Real.sqrt_one] using Real.sqrt_le_sqrt hq₁
  have h₁ : 1 ≤ k⁻¹ := by
    have h := (inv_le_inv₀ (show (0 : ℝ) < 1 by norm_num) hk).2 hk₁
    simpa only [inv_one] using h
  have hAM : q * ρ ≤ ρ ^ 2 + ε := by
    nlinarith only [sq_nonneg (ρ-q),mul_nonneg hρ.le hq.le,hq₂]
  have hratio : ρ / (ρ ^ 2 + ε) ≤ q⁻¹ := by
    rw [div_le_iff₀ hd]
    calc
      ρ = q⁻¹ * (q * ρ) := by rw [← mul_assoc, inv_mul_cancel₀ hq.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hAM (inv_nonneg.mpr hq.le)
  have hw : w ≤ k⁻¹ := by
    have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
    have hw₂ : w ^ 2 = ρ / (ρ ^ 2 + ε) :=
      Real.sq_sqrt (div_nonneg hρ.le hd.le)
    apply (sq_le_sq₀ hw₀ (inv_nonneg.mpr hk.le)).mp
    rw [hw₂,inv_pow,hk₂]
    exact hratio
  have hβ₀ : 0 ≤ β := insertionCutoff_nonneg ζ
  have hβ₁ : β ≤ 1 := insertionCutoff_le_one ζ
  have hOut := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hβ₁)
  have hIn := mul_le_mul_of_nonneg_left hw hβ₀
  change (1 - β) + β * w ≤ k⁻¹
  nlinarith only [hOut,hIn]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq,M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- At the unchanged preglue centre, the actual marked residual has the
quarter-power bound. Its assumptions are precisely the original measured
centre theorem's physical frame bound and original pointwise preglue
profile. The node factor is retained, with no smallness uniform in the node. -/
theorem norm_markedInsertionEquation_zero_le_actualCentreProfile
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hε₁ : ε ≤ 1)
    (hFrame : ∀ z ∈ Floer.openStrip,
      ‖Q.frame 0 z (stripResidual A (Q.map 0) z)‖ ≤ B * residualNorm A (Q.map 0) z)
    (hProfile : ∀ z ∈ Floer.openStrip,
      residualNorm A centre z ≤ C * profile ε (sideCoordinate side node z)) :
    ‖markedInsertionEquation Q 0‖ ≤
      (B*C)*profileLpConst*Real.exp (δ*(|node|+1/4))*Real.sqrt (Real.sqrt ε) := by
  let k := Real.sqrt (Real.sqrt ε)
  let c := (B*C)*profileLpConst*Real.exp (δ*(|node|+1/4))
  let u := Q.equation 0
  let a := faceConformalLpIsometry (E := E) side node Q.scale_pos
  let m := markedDensityIsometry (E := E) side node Q.scale_pos
  let e := markedFlatEquiv (E := E) side node Q.scale_pos
  let V := markedInsertionTargetEquiv (E := E) side node Q.scale_pos
  have hk : 0 < k := Real.sqrt_pos.2 (Real.sqrt_pos.2 Q.scale_pos)
  have hk₂ : k ^ 2 = Real.sqrt ε := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hQ : ‖u‖ ≤ c * Real.sqrt ε :=
    Q.norm_equation_centre_le_actual_weighted_profile hB hC hε₁ hFrame hProfile
  have hFlat : e (a u) =ᵐ[ν] fun p ↦ markedInsertionWeight side node ε p • a u p :=
    faceTargetLpEquiv_ae
      (markedInsertionWeight_continuous side node Q.scale_pos)
      (markedInsertionWeight_lower_pos Q.scale_pos)
      (fun p ↦ (markedInsertionWeight_bounds side node Q.scale_pos p).1)
      (fun p ↦ (markedInsertionWeight_bounds side node Q.scale_pos p).2) (a u)
  have hAE : ∀ᵐ p ∂ν, ‖e (a u) p‖ ≤ k⁻¹ * ‖a u p‖ := by
    filter_upwards [hFlat] with p hp
    have hw : 0 ≤ markedInsertionWeight side node ε p :=
      ((markedInsertionWeight_lower_pos Q.scale_pos).trans_le
        (markedInsertionWeight_bounds side node Q.scale_pos p).1).le
    rw [hp,norm_smul,Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right
      (markedInsertionWeight_le_quarterInv side node Q.scale_pos hε₁ p) (norm_nonneg _)
  have hNew : ‖V u‖ ≤ k⁻¹ * ‖u‖ := by
    have he := Lp.norm_le_mul_norm_of_ae_le_mul hAE
    rw [a.norm_map] at he
    change ‖m.symm (a.symm (e (a u)))‖ ≤ _
    rw [m.symm.norm_map,a.symm.norm_map]
    exact he
  have hEq : markedInsertionEquation Q 0 = V u := by
    simp only [markedInsertionEquation,map_zero,V,u]
  have hScale : k⁻¹ * Real.sqrt ε = k := by
    rw [← hk₂,pow_two,← mul_assoc,inv_mul_cancel₀ hk.ne',one_mul]
  change ‖markedInsertionEquation Q 0‖ ≤ c * k
  rw [hEq]
  calc
    ‖V u‖ ≤ k⁻¹ * ‖u‖ := hNew
    _ ≤ k⁻¹ * (c * Real.sqrt ε) :=
      mul_le_mul_of_nonneg_left hQ (inv_nonneg.mpr hk.le)
    _ = c * (k⁻¹ * Real.sqrt ε) := by ring
    _ = c * k := by rw [hScale]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedInsertionWeight_le_quarterInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedInsertionWeight_le_quarterInv

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_markedInsertionEquation_zero_le_actualCentreProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.norm_markedInsertionEquation_zero_le_actualCentreProfile

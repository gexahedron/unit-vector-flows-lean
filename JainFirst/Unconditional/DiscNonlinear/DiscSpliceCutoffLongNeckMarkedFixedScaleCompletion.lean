module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedCayley
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredOperator

/-! A fixed-positive-scale change of completion for the original measured
disc-face equation. The extra norm multiplier equals the published marked
weight on the insertion core and equals one outside the original insertion.
The physical state, traces and represented residual are unchanged. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeInterface.V2 NativeDiscFacePreglue TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

/-- Use the ORIGINAL insertion cutoff, not the balanced lift cutoff. -/
def markedInsertionWeight (side : Bool) (node ε : ℝ) (p : Point) : ℝ :=
  let ζ := sideCoordinate side node p
  let β := insertionCutoff ζ
  (1 - β) + β * markedPunctureNeckWeight ε ζ

theorem markedInsertionWeight_eq_core (side : Bool) (node ε : ℝ) {p : Point}
    (hp : ‖sideCoordinate side node p‖ ≤ 1 / 8) :
    markedInsertionWeight side node ε p =
      markedPunctureNeckWeight ε (sideCoordinate side node p) := by
  simp [markedInsertionWeight, insertionCutoff_one hp]

theorem markedInsertionWeight_eq_exterior (side : Bool) (node ε : ℝ) {p : Point}
    (hp : 1 / 4 ≤ ‖sideCoordinate side node p‖) :
    markedInsertionWeight side node ε p = 1 := by
  simp [markedInsertionWeight, insertionCutoff_eq_zero hp]

theorem markedInsertionWeight_continuous (side : Bool) (node : ℝ)
    {ε : ℝ} (hε : 0 < ε) : Continuous (markedInsertionWeight side node ε) := by
  let ζ := sideCoordinate side node
  let ρ := fun p ↦ radialRadius ε (ζ p)
  let β := fun p ↦ insertionCutoff (ζ p)
  have hc : Continuous ζ := (sideCoordinate_contDiff side node).continuous
  have hr : Continuous ρ := (contDiff_radialRadius hε).continuous.comp hc
  have hb : Continuous β := insertionCutoff_contDiff.continuous.comp hc
  have hw : Continuous (fun p ↦ markedPunctureNeckWeight ε (ζ p)) :=
    Real.continuous_sqrt.comp (hr.div ((hr.pow 2).add continuous_const)
      fun p ↦ (add_pos_of_nonneg_of_pos (sq_nonneg (ρ p)) hε).ne')
  exact (continuous_const.sub hb).add (hb.mul hw)

theorem markedInsertionWeight_bounds (side : Bool) (node : ℝ)
    {ε : ℝ} (hε : 0 < ε) (p : Point) :
    Real.sqrt ((ε + 2)⁻¹) ≤ markedInsertionWeight side node ε p ∧
      markedInsertionWeight side node ε p ≤ max 1 (Real.sqrt (ε⁻¹)) := by
  let ζ := sideCoordinate side node p
  let β := insertionCutoff ζ
  let ρ := radialRadius ε ζ
  let w := markedPunctureNeckWeight ε ζ
  let m := Real.sqrt ((ε + 2)⁻¹)
  let M := max 1 (Real.sqrt (ε⁻¹))
  have hβ₀ : 0 ≤ β := insertionCutoff_nonneg ζ
  have hβ₁ : β ≤ 1 := insertionCutoff_le_one ζ
  have hρ : 0 < ρ := radialRadius_pos hε ζ
  have hερ : ε ≤ ρ := le_radialRadius ε ζ
  have hd : 0 < ρ ^ 2 + ε := add_pos_of_nonneg_of_pos (sq_nonneg ρ) hε
  have hmd : 0 < ε + 2 := by linarith
  have hm₁ : m ≤ 1 := by
    change Real.sqrt ((ε + 2)⁻¹) ≤ 1
    rw [← Real.sqrt_one]
    have hi := (inv_le_inv₀ hmd (show (0 : ℝ) < 1 by norm_num)).2
      (show (1 : ℝ) ≤ ε + 2 by linarith)
    exact Real.sqrt_le_sqrt (by simpa only [inv_one] using hi)
  have hw₁ : w ≤ M := by
    have hq : ρ / (ρ ^ 2 + ε) ≤ ε⁻¹ := by
      rw [div_le_iff₀ hd]
      have hmul := mul_le_mul_of_nonneg_right hερ hρ.le
      have hh : ε * ρ ≤ ρ ^ 2 + ε := by nlinarith
      calc
        ρ = ε⁻¹ * (ε * ρ) := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hε.le)
    exact (Real.sqrt_le_sqrt hq).trans (le_max_right 1 _)
  change m ≤ (1 - β) + β * w ∧ (1 - β) + β * w ≤ M
  refine ⟨?_, ?_⟩
  · by_cases hf : 1 / 4 ≤ ‖ζ‖
    · have hβ : β = 0 := insertionCutoff_eq_zero hf
      simpa only [hβ, sub_zero, zero_mul, add_zero] using hm₁
    · have hζ : ‖ζ‖ ≤ 1 := by linarith [lt_of_not_ge hf]
      have hρsq : ρ ^ 2 = ε ^ 2 + ‖ζ‖ ^ 2 := radialRadius_sq ε ζ
      have hζsq : ‖ζ‖ ^ 2 ≤ 1 := by
        nlinarith [mul_nonneg (norm_nonneg ζ) (sub_nonneg.mpr hζ)]
      have hρ₁ : ρ ≤ ε + 1 := by
        have hsq : ρ ^ 2 ≤ (ε + 1) ^ 2 := by nlinarith
        exact (sq_le_sq₀ hρ.le (by linarith)).mp hsq
      have hh : ρ ^ 2 + ε ≤ (ε + 2) * ρ := by
        nlinarith [mul_le_mul_of_nonneg_right hρ₁ hρ.le]
      have hmw : m ≤ w := by
        apply Real.sqrt_le_sqrt
        change (ε + 2)⁻¹ ≤ ρ / (ρ ^ 2 + ε)
        rw [le_div_iff₀ hd]
        calc
          _ ≤ (ε + 2)⁻¹ * ((ε + 2) * ρ) :=
            mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hmd.le)
          _ = ρ := by rw [← mul_assoc, inv_mul_cancel₀ hmd.ne', one_mul]
      have h₁ := mul_le_mul_of_nonneg_left hm₁ (sub_nonneg.mpr hβ₁)
      have h₂ := mul_le_mul_of_nonneg_left hmw hβ₀
      nlinarith
  · have h₁ := mul_le_mul_of_nonneg_left (le_max_left 1 (Real.sqrt (ε⁻¹)))
      (sub_nonneg.mpr hβ₁)
    have h₂ := mul_le_mul_of_nonneg_left hw₁ hβ₀
    change _ ≤ (1 - β) * M at h₁
    nlinarith

theorem markedInsertionWeight_lower_pos {ε : ℝ} (hε : 0 < ε) :
    0 < Real.sqrt ((ε + 2)⁻¹) := by positivity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def markedFlatEquiv (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    StripLp (E := E) 4 ≃L[ℝ] StripLp (E := E) 4 :=
  faceTargetLpEquiv (markedInsertionWeight_continuous side node hε)
    (markedInsertionWeight_lower_pos hε)
    (fun p ↦ (markedInsertionWeight_bounds side node hε p).1)
    (fun p ↦ (markedInsertionWeight_bounds side node hε p).2)

private theorem markedFlatEquiv_ae (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : StripLp (E := E) 4) :
    markedFlatEquiv side node hε u =ᵐ[ν] fun p ↦ markedInsertionWeight side node ε p • u p :=
  faceTargetLpEquiv_ae _ _ _ _ u

/-- Literal old smooth tested generator, all three original weak jet slots
and both original trace conditions, with only its norm encoding changed. -/
def markedInsertionEncodedCore (side : Bool) (node ε δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ E) :
    Set (StripLp (E := E × E × E) 4) :=
  {u | ∃ ξ : Point → E, ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧ HasCompactSupport ξ ∧
    (∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s) ∧
    (u : Point → E × E × E) =ᵐ[ν] fun p ↦ markedInsertionWeight side node ε p •
      faceJetDiagonal (faceSqrtFactor side node ε p) (stripJet δ ξ p)}

def MarkedInsertionW1p (side : Bool) (node ε δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ E) : Submodule ℝ (StripLp (E := E × E × E) 4) :=
  (Submodule.span ℝ (markedInsertionEncodedCore side node ε δ planes)).topologicalClosure

theorem markedFlatEquiv_image_core (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    markedFlatEquiv (E := E × E × E) side node hε ''
      conformalEncodedCore (faceSqrtFactor side node ε) δ planes =
        markedInsertionEncodedCore side node ε δ planes := by
  let e := markedFlatEquiv (E := E × E × E) side node hε
  ext u
  constructor
  · rintro ⟨v, ⟨ξ, hs, hc, hp, hv⟩, rfl⟩
    refine ⟨ξ, hs, hc, hp, ?_⟩
    filter_upwards [markedFlatEquiv_ae side node hε v, hv] with p h₁ h₂
    exact h₁.trans (congrArg (fun z : E × E × E ↦ markedInsertionWeight side node ε p • z) h₂)
  · rintro ⟨ξ, hs, hc, hp, hu⟩
    refine ⟨e.symm u, ⟨ξ, hs, hc, hp, ?_⟩, e.apply_symm_apply u⟩
    have he : (e (e.symm u) : Point → E × E × E) =ᵐ[ν]
        fun p ↦ markedInsertionWeight side node ε p • (e.symm u) p :=
      markedFlatEquiv_ae side node hε (e.symm u)
    rw [e.apply_symm_apply] at he
    filter_upwards [he, hu] with p h₁ h₂
    have hne := ((markedInsertionWeight_lower_pos hε).trans_le
      (markedInsertionWeight_bounds side node hε p).1).ne'
    have hh := congrArg (fun z : E × E × E ↦ (markedInsertionWeight side node ε p)⁻¹ • z)
      (h₁.symm.trans h₂)
    simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using hh

/-- The extension from the SAME original generator spans to their
completions. This is bounded and invertible at this fixed scale only. -/
def markedInsertionSourceEquiv (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    FaceConformalW1p side node ε δ planes ≃L[ℝ] MarkedInsertionW1p side node ε δ planes := by
  let e := markedFlatEquiv (E := E × E × E) side node hε
  let U := conformalEncodedCore (faceSqrtFactor side node ε) δ planes
  let V := markedInsertionEncodedCore side node ε δ planes
  let s := Submodule.span ℝ U
  let t := Submodule.span ℝ V
  have himg : s.topologicalClosure.map e.toLinearEquiv.toLinearMap = t.topologicalClosure := by
    apply SetLike.coe_injective
    change e.toHomeomorph '' closure (s : Set (StripLp (E := E × E × E) 4)) =
      closure (t : Set (StripLp (E := E × E × E) 4))
    refine (e.toHomeomorph.image_closure _).trans (congrArg closure ?_)
    let g : StripLp (E := E × E × E) 4 →ₗ[ℝ] StripLp (E := E × E × E) 4 :=
      e.toLinearEquiv.toLinearMap
    have hc : g '' U = V := markedFlatEquiv_image_core side node hε δ planes
    have ht : s.map g = t := by
      change (Submodule.span ℝ U).map g = Submodule.span ℝ V
      rw [Submodule.map_span, hc]
    change g '' (s : Set (StripLp (E := E × E × E) 4)) = _
    exact (Submodule.map_coe g s).symm.trans
      (congrArg (fun A : Submodule ℝ (StripLp (E := E × E × E) 4) ↦
        (A : Set (StripLp (E := E × E × E) 4))) ht)
  exact e.ofSubmodules _ _ himg

theorem markedInsertionSourceEquiv_ae (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)
    (u : FaceConformalW1p side node ε δ planes) :
    ((markedInsertionSourceEquiv side node hε δ planes u).val : Point → E × E × E) =ᵐ[ν]
      fun p ↦ markedInsertionWeight side node ε p • u.val p :=
  markedFlatEquiv_ae side node hε u.val

/-- The full measured target. The multiplier is in its measure, not in
the value of the physical residual. -/
def markedInsertionMeasure (side : Bool) (node ε : ℝ) : Measure Point :=
  (faceConformalMeasure side node ε).withDensity
    (fun p ↦ ‖markedInsertionWeight side node ε p‖ₑ ^ (4 : ℝ≥0∞).toReal)

def markedDensityIsometry (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Lp E 4 (markedInsertionMeasure side node ε) ≃ₗᵢ[ℝ] Lp E 4 (faceConformalMeasure side node ε) :=
  weightLpEquiv (K := ℝ) (V := E) (p := 4) (w := markedInsertionWeight side node ε)
    (by norm_num) (markedInsertionWeight_continuous side node hε).aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ((markedInsertionWeight_lower_pos hε).trans_le
      (markedInsertionWeight_bounds side node hε p).1).ne')

def markedInsertionTargetEquiv (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Lp E 4 (faceConformalMeasure side node ε) ≃L[ℝ] Lp E 4 (markedInsertionMeasure side node ε) :=
  ((faceConformalLpIsometry side node hε).toContinuousLinearEquiv.trans
    ((markedFlatEquiv side node hε).trans
      (faceConformalLpIsometry side node hε).symm.toContinuousLinearEquiv)).trans
        (markedDensityIsometry side node hε).symm.toContinuousLinearEquiv

/-- In the changed target the underlying function is the same a.e.,
not its product by the insertion multiplier. -/
theorem markedInsertionTargetEquiv_ae (side : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : Lp E 4 (faceConformalMeasure side node ε)) :
    markedInsertionTargetEquiv side node hε u =ᵐ[markedInsertionMeasure side node ε] u := by
  let μ := faceConformalMeasure side node ε
  let μ' := markedInsertionMeasure side node ε
  let v := markedInsertionWeight side node ε
  let a := faceMeasureRoot side node ε
  let I := faceConformalLpIsometry (E := E) side node hε
  let oldEncoded := I u
  let newEncoded := markedFlatEquiv side node hε oldEncoded
  let changed := I.symm newEncoded
  have hOld : μ ≪ ν := withDensity_absolutelyContinuous _ _
  have hNew : μ' ≪ μ := withDensity_absolutelyContinuous _ _
  have ha : AEStronglyMeasurable a ν :=
    ((faceSqrtFactor_continuous side node hε).inv₀
      (fun p ↦ (faceSqrtFactor_pos side node hε p).ne')).aestronglyMeasurable
  have ha₀ (p : Point) : a p ≠ 0 :=
    inv_ne_zero (faceSqrtFactor_pos side node hε p).ne'
  have hv : AEStronglyMeasurable v μ :=
    (markedInsertionWeight_continuous side node hε).aestronglyMeasurable
  have hv₀ (p : Point) : v p ≠ 0 :=
    ((markedInsertionWeight_lower_pos hε).trans_le (markedInsertionWeight_bounds side node hε p).1).ne'
  have h₁ : oldEncoded =ᵐ[ν] (fun p ↦ a p • u p) :=
    weightLpEquiv_ae (K := ℝ) (V := E) (μ := ν) (p := 4) (w := a)
      (by norm_num) ha (Eventually.of_forall ha₀) u
  have h₂ : newEncoded =ᵐ[ν] (fun p ↦ v p • oldEncoded p) :=
    markedFlatEquiv_ae side node hε oldEncoded
  have h₃ : changed =ᵐ[μ] (fun p ↦ (a p)⁻¹ • newEncoded p) :=
    (weightLpEquiv_symm_ae (K := ℝ) (V := E) (μ := ν) (p := 4) (w := a)
      (by norm_num) ha (Eventually.of_forall ha₀) newEncoded).filter_mono hOld.ae_le
  have h₄ : (markedDensityIsometry side node hε).symm changed =ᵐ[μ'] (fun p ↦ (v p)⁻¹ • changed p) :=
    (weightLpEquiv_symm_ae (K := ℝ) (V := E) (μ := μ) (p := 4) (w := v)
      (by norm_num) hv (Eventually.of_forall hv₀) changed).filter_mono hNew.ae_le
  have hac := (hNew.trans hOld).ae_le
  filter_upwards [h₁.filter_mono hac, h₂.filter_mono hac, h₃.filter_mono hNew.ae_le, h₄]
    with p hp₁ hp₂ hp₃ hp₄
  change ((markedDensityIsometry side node hε).symm changed) p = _
  rw [hp₄, hp₃, hp₂, hp₁]
  have hscalar : (v p)⁻¹ * ((a p)⁻¹ * (v p * a p)) = 1 := by
    calc
      _ = ((v p)⁻¹ * v p) * ((a p)⁻¹ * a p) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ (hv₀ p), inv_mul_cancel₀ (ha₀ p), one_mul]
  simp only [smul_smul, hscalar, one_smul]

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "Xₘ" => MarkedInsertionW1p side node ε δ Q.native.chart.planes
local notation "Yₘ" => Lp E 4 (markedInsertionMeasure side node ε)

def markedInsertionEquation (b : Xₘ) : Yₘ :=
  markedInsertionTargetEquiv side node Q.scale_pos
    (Q.equation ((markedInsertionSourceEquiv side node Q.scale_pos δ Q.native.chart.planes).symm b))

/-- On the exact same represented region and core, transport selects no
different physical state and preserves every zero in both directions. -/
theorem markedInsertionEquation_same_Q (b : X) (p : Point) :
    let U := markedInsertionSourceEquiv side node Q.scale_pos δ Q.native.chart.planes
    let a := U b
    (a ∈ U.symm ⁻¹' Q.region ↔ b ∈ Q.region) ∧
    (a ∈ U.symm ⁻¹' Q.core ↔ b ∈ Q.core) ∧
    Q.map (U.symm a) = Q.map b ∧ Q.readValue (U.symm a) p = Q.readValue b p ∧
    (markedInsertionEquation Q a = 0 ↔ Q.equation b = 0) ∧
    (markedInsertionEquation Q a : Point → E) =ᵐ[markedInsertionMeasure side node ε]
      (Q.equation b : Point → E) := by
  let U := markedInsertionSourceEquiv side node Q.scale_pos δ Q.native.chart.planes
  let V := markedInsertionTargetEquiv (E := E) side node Q.scale_pos
  have hback : U.symm (U b) = b := U.symm_apply_apply b
  have hEq : markedInsertionEquation Q (U b) = V (Q.equation b) := by
    change V (Q.equation (U.symm (U b))) = V (Q.equation b)
    rw [hback]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change U.symm (U b) ∈ Q.region ↔ b ∈ Q.region
    rw [hback]
  · change U.symm (U b) ∈ Q.core ↔ b ∈ Q.core
    rw [hback]
  · change Q.map (U.symm (U b)) = Q.map b
    rw [hback]
  · change Q.readValue (U.symm (U b)) p = Q.readValue b p
    rw [hback]
  · change markedInsertionEquation Q (U b) = 0 ↔ Q.equation b = 0
    rw [hEq]
    constructor
    · intro h
      exact V.injective (h.trans (map_zero V).symm)
    · intro h
      rw [h, map_zero]
  · change (markedInsertionEquation Q (U b) : Point → E) =ᵐ[markedInsertionMeasure side node ε]
      (Q.equation b : Point → E)
    rw [hEq]
    exact markedInsertionTargetEquiv_ae side node Q.scale_pos (Q.equation b)

/-- Literal bounded conjugate of the same original measured derivative at
the unchanged preglue centre, with no bound uniform in the scale. -/
theorem markedInsertionEquation_hasFDerivAt_zero :
    let U := markedInsertionSourceEquiv side node Q.scale_pos δ Q.native.chart.planes
    let V := markedInsertionTargetEquiv (E := E) side node Q.scale_pos
    HasFDerivAt (markedInsertionEquation Q)
      (V.toContinuousLinearMap.comp (Q.derivative.comp U.symm.toContinuousLinearMap)) 0 := by
  let U := markedInsertionSourceEquiv side node Q.scale_pos δ Q.native.chart.planes
  let V := markedInsertionTargetEquiv (E := E) side node Q.scale_pos
  have hQ : HasFDerivAt Q.equation Q.derivative (U.symm (0 : Xₘ)) := by
    simpa only [map_zero] using Q.equation_hasFDerivAt_zero
  have hD := hQ.comp (0 : Xₘ) U.symm.toContinuousLinearMap.hasFDerivAt
  exact V.toContinuousLinearMap.hasFDerivAt.comp 0 hD

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedInsertionEquation_same_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedInsertionEquation_same_Q

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedInsertionEquation_hasFDerivAt_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedInsertionEquation_hasFDerivAt_zero

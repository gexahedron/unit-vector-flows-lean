module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalCancellation
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckAngularTrace

/-! Bound the two true angular endpoints by the same native source.
Only the unsubtracted value and the two actual weighted first slots
are used: no angular average is discarded. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => ℝ × ℝ
local notation "K" => Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) Real.pi

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_strip_core_value_le (ξ : Point → E)
    (side : Bool) (node ε δ : ℝ) (hδ : 0 ≤ δ) (z : Point) :
    ‖ξ z‖ ≤ ‖originalDiscNeckCoreJets side node ε δ ξ z‖ := by
  let w := Real.exp (δ * |z.1|)
  have hw : 1 ≤ w := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by positivity)
  have hJ : ‖w • ξ z‖ ≤ ‖originalDiscNeckCoreJets side node ε δ ξ z‖ := by
    rw [Prod.norm_def]; exact le_max_left _ _
  calc
    _ ≤ w * ‖ξ z‖ := by simpa using mul_le_mul_of_nonneg_right hw (norm_nonneg (ξ z))
    _ = ‖w • ξ z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    _ ≤ _ := hJ

private theorem norm_strip_core_angular_le
    (ξ : Point → E) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (side : Bool) (node : ℝ) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hHead : Real.exp (-R) < 1/8) {q : Point} (hq : q ∈ K) :
    let p := discNeckLogPolar side node R
    let ε := Real.exp (-3 * R)
    ‖fderivWithin ℝ (ξ ∘ p) K q (0,1)‖ ≤ 4 * ‖originalDiscNeckCoreJets side node ε δ ξ (p q)‖ := by
  let p := discNeckLogPolar side node R
  let z := p q
  let ε := Real.exp (-3 * R)
  let a := faceSourceFactor side node ε z
  let r := discNeckLogRadius R q.1
  let w := Real.exp (δ * |z.1|)
  let B := ‖originalDiscNeckCoreJets side node ε δ ξ z‖
  let D := fderivWithin ℝ ξ Floer.closedStrip z
  have hw : 1 ≤ w := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by positivity)
  have ha : 0 < a := faceSourceFactor_pos side node (Real.exp_pos _) z
  have hRatio : r / a ≤ 2 := (discNeckLogPolar_ratio side node hR hHead hq).2.2
  have hScale : r ≤ 2 * (a * w) := by
    have hr := (div_le_iff₀ ha).1 hRatio
    exact hr.trans (by nlinarith [mul_le_mul_of_nonneg_left hw ha.le])
  have hwN (v : E) : ‖(a * w) • v‖ = (a * w) * ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha.le (zero_le_one.trans hw))]
  have hB₁ : (a * w) * ‖D (1,0)‖ ≤ B := by
    change _ ≤ ‖(w • ξ z,(a*w) • D (1,0),(a*w) • D (0,1))‖
    rw [← hwN,Prod.norm_def,Prod.norm_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hB₂ : (a * w) * ‖D (0,1)‖ ≤ B := by
    change _ ≤ ‖(w • ξ z,(a*w) • D (1,0),(a*w) • D (0,1))‖
    rw [← hwN,Prod.norm_def,Prod.norm_def]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hx : ‖-Real.sin q.2 • D (1,0)‖ ≤ ‖D (1,0)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have hy : ‖Real.cos q.2 • D (0,1)‖ ≤ ‖D (0,1)‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  have hr : 0 < r := discNeckLogRadius_pos R q.1
  have hs : |sideSign side * r| = r := by
    cases side <;> simp [sideSign,abs_of_pos hr]
  change ‖fderivWithin ℝ (ξ ∘ p) K q (0,1)‖ ≤ 4 * B
  rw [(discNeckLogPolar_pullback_within_firstJets ξ hξ side node hR hq).2,
    norm_smul,Real.norm_eq_abs,hs]
  calc
    _ ≤ r * (‖D (1,0)‖ + ‖D (0,1)‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hx hy)) hr.le
    _ ≤ (2 * (a * w)) * (‖D (1,0)‖ + ‖D (0,1)‖) := by gcongr
    _ ≤ 4 * B := by nlinarith [hB₁,hB₂]

variable [CompleteSpace E]

/-- The literal original physical angular endpoints on each longitudinal
slice, before any choice of longitudinal measure. -/
theorem discNeckOriginalCore_angularTrace_slice_norm_le
    (ξ : Point → E) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (side : Bool) (node : ℝ) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hHead : Real.exp (-R) < 1/8) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    let p := discNeckLogPolar side node R
    let ε := Real.exp (-3 * R)
    let M := fun q : Point ↦ ‖originalDiscNeckCoreJets side node ε δ ξ (p q)‖
    ‖ξ (p (s,0))‖ + ‖ξ (p (s,Real.pi))‖ ≤ (2 / Real.pi + 4) * ∫ t in 0..Real.pi, M (s,t) := by
  let p := discNeckLogPolar side node R
  let ε := Real.exp (-3 * R)
  let f := ξ ∘ p
  let d : Point → E := fun q ↦ fderivWithin ℝ f K q (0,1)
  let M : Point → ℝ := fun q ↦ ‖originalDiscNeckCoreJets side node ε δ ξ (p q)‖
  have hε : 0 < ε := Real.exp_pos _
  have hf := discNeckLogPolar_pullback_contDiffOn ξ hξ side node hR
  have hK := uniqueDiffOn_Icc_zero_one.prod (uniqueDiffOn_Icc Real.pi_pos)
  have hd : ContinuousOn d K :=
    (hf.continuousOn_fderivWithin hK le_rfl).clm_apply continuousOn_const
  have hM : ContinuousOn M K :=
    ((continuousOn_originalDiscNeckCoreJets side node hε δ ξ hξ).comp
      (contDiff_discNeckLogPolar side node R).continuous.continuousOn
      (discNeckLogPolar_mapsTo_closedStrip side node hR)).norm
  have hq : MapsTo (fun t : ℝ ↦ (s,t)) (Icc 0 Real.pi) K :=
    fun _ ht ↦ ⟨hs,ht⟩
  have hC : Continuous (fun t : ℝ ↦ (s,t)) := continuous_const.prodMk continuous_id
  have hh := longNeck_angular_trace_le (fun t ↦ f (s,t)) (fun t ↦ d (s,t))
    Real.pi_pos.le (hf.continuousOn.comp hC.continuousOn hq)
    (hd.comp hC.continuousOn hq)
    (fun _ ht ↦ discNeckLogRectangle_hasDerivWithinAt_angular f hf hs ht)
  have hU := (hf.continuousOn.comp hC.continuousOn hq).norm
  have hD := (hd.comp hC.continuousOn hq).norm
  have hMs := hM.comp hC.continuousOn hq
  have h₁ : (∫ t in 0..Real.pi, ‖f (s,t)‖) ≤ ∫ t in 0..Real.pi, M (s,t) :=
    intervalIntegral.integral_mono_on Real.pi_pos.le
      (hU.intervalIntegrable_of_Icc Real.pi_pos.le)
      (hMs.intervalIntegrable_of_Icc Real.pi_pos.le)
      (fun t _ ↦ norm_strip_core_value_le ξ side node ε δ hδ (p (s,t)))
  have h₂ : (∫ t in 0..Real.pi, ‖d (s,t)‖) ≤ ∫ t in 0..Real.pi, 4 * M (s,t) :=
    intervalIntegral.integral_mono_on Real.pi_pos.le
      (hD.intervalIntegrable_of_Icc Real.pi_pos.le)
      ((continuousOn_const.mul hMs).intervalIntegrable_of_Icc Real.pi_pos.le)
      (fun t ht ↦ norm_strip_core_angular_le ξ hξ side node hδ hR hHead ⟨hs,ht⟩)
  rw [intervalIntegral.integral_const_mul] at h₂
  have h : ‖f (s,0)‖ + ‖f (s,Real.pi)‖ ≤
      (2 * (∫ t in 0..Real.pi, M (s,t)) +
        Real.pi * (4 * ∫ t in 0..Real.pi, M (s,t))) / Real.pi :=
    (le_div_iff₀ Real.pi_pos).2 (by
      nlinarith only [hh,h₁,mul_le_mul_of_nonneg_left h₂ Real.pi_pos.le])
  change ‖f (s,0)‖ + ‖f (s,Real.pi)‖ ≤
    (2 / Real.pi + 4) * ∫ t in 0..Real.pi, M (s,t)
  calc
    _ ≤ (2 * (∫ t in 0..Real.pi, M (s,t)) +
        Real.pi * (4 * ∫ t in 0..Real.pi, M (s,t))) / Real.pi := h
    _ = _ := by field_simp [Real.pi_ne_zero]

/-- On the physical curved core the angular endpoint cost is bounded
by a constant independent of R times the native bulk jet integral. -/
theorem discNeckOriginalCore_angularTrace_norm_le
    (ξ : Point → E) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (side : Bool) (node : ℝ) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hHead : Real.exp (-R) < 1/8) :
    let p := discNeckLogPolar side node R
    let ε := Real.exp (-3 * R)
    let M := fun q : Point ↦ ‖originalDiscNeckCoreJets side node ε δ ξ (p q)‖
    (∫ s in Ioo (0 : ℝ) 1, ‖ξ (p (s,0))‖ + ‖ξ (p (s,Real.pi))‖) ≤
      (2 / Real.pi + 4) * ∫ q in discNeckLogRectangle, M q := by
  let p := discNeckLogPolar side node R
  let ε := Real.exp (-3 * R)
  let f := ξ ∘ p
  let M : Point → ℝ := fun q ↦ ‖originalDiscNeckCoreJets side node ε δ ξ (p q)‖
  have hε : 0 < ε := Real.exp_pos _
  have hf := discNeckLogPolar_pullback_contDiffOn ξ hξ side node hR
  have hM : ContinuousOn M K :=
    ((continuousOn_originalDiscNeckCoreJets side node hε δ ξ hξ).comp
      (contDiff_discNeckLogPolar side node R).continuous.continuousOn
      (discNeckLogPolar_mapsTo_closedStrip side node hR)).norm
  let I := Ioo (0 : ℝ) 1
  let m := (volume : Measure ℝ).restrict I
  let n := (volume : Measure ℝ).restrict (Ioo 0 Real.pi)
  have hIntM : Integrable M (m.prod n) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (hM.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  let g (s : ℝ) := ‖f (s,0)‖ + ‖f (s,Real.pi)‖
  have hg (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
      ContinuousOn (fun s : ℝ ↦ ‖f (s,t)‖) (Icc (0 : ℝ) 1) :=
    (hf.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs ↦ ⟨hs,ht⟩)).norm
  have hGcont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (hg 0 ⟨le_rfl,Real.pi_pos.le⟩).add (hg Real.pi ⟨Real.pi_pos.le,le_rfl⟩)
  have hIntG : Integrable g m :=
    (hGcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hMeasure : m.prod n = (volume : Measure Point).restrict discNeckLogRectangle := by
    dsimp only [m,n,I]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod,discNeckLogRectangle]
  change (∫ s, g s ∂m) ≤ (2 / Real.pi + 4) *
    ∫ q, M q ∂(volume : Measure Point).restrict discNeckLogRectangle
  rw [← hMeasure,integral_prod M hIntM,← integral_const_mul]
  apply setIntegral_mono_on hIntG (hIntM.integral_prod_left.const_mul _) measurableSet_Ioo
  intro s hs
  have hInner : ∫ t, M (s,t) ∂n = ∫ t in 0..Real.pi, M (s,t) := by
    dsimp only [n]
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hInner]
  exact discNeckOriginalCore_angularTrace_slice_norm_le ξ hξ side node hδ hR hHead (Ioo_subset_Icc_self hs)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalCore_angularTrace_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalCore_angularTrace_norm_le

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalCore_angularTrace_slice_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalCore_angularTrace_slice_norm_le

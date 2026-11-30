module

public import JainFirst.Native.StripAnalysis.StripScalarModeWeak
public import JainFirst.Native.StripAnalysis.StripScalarWeakTrajectory
public import JainFirst.Native.StripAnalysis.StripScalarModalProfile
public import JainFirst.Native.StripAnalysis.StripModalOrthogonality
public import JainFirst.Native.StripAnalysis.StripModalReadout
public import JainFirst.Native.StripAnalysis.StripModalWindowBounds

/-! Count the forward modes in the kernel of the literal W¹⁴ scalar strip operator. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Longitudinal" => (ℝ →ₘ[(volume : Measure ℝ)] ℝ)
local notation "P" => scalarStripRealPlanes
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private def scalarExpClass (B : ℝ → ℝ) (hB : Continuous B) : Longitudinal :=
  AEEqFun.mk (fun s ↦ Real.exp (B s)) hB.rexp.aestronglyMeasurable

private theorem scalarExpClass_ae {B : ℝ → ℝ} (hB : Continuous B) :
    scalarExpClass B hB =ᵐ[volume] fun s ↦ Real.exp (B s) :=
  AEEqFun.coeFn_mk _ _

private theorem scalarExpClass_ne_zero {B : ℝ → ℝ} (hB : Continuous B) :
    scalarExpClass B hB ≠ 0 := by
  intro hz
  have h := (scalarExpClass_ae hB).symm.trans
    (show (scalarExpClass B hB : ℝ → ℝ) =ᵐ[volume] 0 from hz ▸ AEEqFun.coeFn_zero)
  obtain ⟨s, hs⟩ := h.exists
  exact (Real.exp_ne_zero (B s)) hs

private theorem scalarStripKernel_mode_solution
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : (scalarStripOperator q δ 4).ker) (k : ℤ) :
    ∃ c : ℝ, scalarStripModeSlice k (stripSobolevValue δ hδ P 4 x.val) =ᵐ[volume]
      fun s ↦ Real.exp (-scalarStripModePrimitive q k s) * c := by
  let V := stripSobolevValue δ hδ P 4
  have hx : scalarStripOperator q δ 4 x.val = 0 := x.property
  refine exists_ae_eq_scalarTrajectory_of_weak (scalarStripModeSlice k (V x.val))
    (scalarStripModePrimitive q k) (scalarStripModePotential q k)
    (locallyIntegrable_scalarStripModeSlice (by norm_num) (Lp.memLp (V x.val)) k)
    (contDiff_scalarStripModePrimitive hq k) (hasDerivAt_scalarStripModePrimitive q.continuous k) ?_
  exact fun φ hφ hφC ↦ scalarStripKernel_mode_weak q δ hδ x.val hx k φ hφ hφC

private theorem tendsto_neg_primitive_atBot {q : ℝ → ℝ} (hq : Continuous q) (k : ℤ)
    {R left : ℝ} (hleft : ∀ s ≤ -R, q s = left) (h : 0 < scalarStripModeRate k + left) :
    Tendsto (fun s ↦ -scalarStripModePrimitive q k s) atBot atTop := by
  have hl := (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot).const_mul_atBot_of_neg (neg_lt_zero.mpr h)
  have hA := hl.atTop_add (tendsto_const_nhds (x := -scalarStripModePrimitive q k (-R) -
    R * (scalarStripModeRate k + left)))
  apply hA.congr'
  filter_upwards [eventually_le_atBot (-R)] with s hs
  rw [scalarStripModePrimitive_left hq k hleft hs, id_eq]
  ring

private theorem tendsto_neg_primitive_atTop {q : ℝ → ℝ} (hq : Continuous q) (k : ℤ)
    {R right : ℝ} (hright : ∀ s ≥ R, q s = right) (h : scalarStripModeRate k + right < 0) :
    Tendsto (fun s ↦ -scalarStripModePrimitive q k s) atTop atTop := by
  have hr := (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_mul_atTop (neg_pos.mpr h)
  have hA := hr.atTop_add (tendsto_const_nhds (x := -scalarStripModePrimitive q k R +
    R * (scalarStripModeRate k + right)))
  apply hA.congr'
  filter_upwards [eventually_ge_atTop R] with s hs
  rw [scalarStripModePrimitive_right hq k hright hs, id_eq]
  ring

private theorem exists_scalarStripKernel_mode_state
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {δ R left right : ℝ}
    (hδ : 0 ≤ δ) (hleft : ∀ s ≤ -R, q s = left) (hright : ∀ s ≥ R, q s = right)
    {k : ℤ} (hk : k ∈ scalarStripForwardModes left right)
    (hl : δ < |scalarStripModeRate k + left|) (hr : δ < |scalarStripModeRate k + right|) :
    ∃ x : (scalarStripOperator q δ 4).ker,
      (stripSobolevValue δ hδ P 4 x.val : Point → ℂ) =ᵐ[μStrip]
        scalarStripModeField k (fun s ↦ Real.exp (-scalarStripModePrimitive q k s)) := by
  let B := scalarStripModePrimitive q k
  let b := scalarStripModePotential q k
  let u := fun s ↦ Real.exp (-B s)
  have hsign : scalarStripModeRate k + left < 0 ∧ 0 < scalarStripModeRate k + right := hk
  let rate := min |scalarStripModeRate k + left| |scalarStripModeRate k + right|
  have hl' : scalarStripModeRate k + left ≤ -rate := by
    have h : rate ≤ -(scalarStripModeRate k + left) :=
      (min_le_left _ _).trans_eq (abs_of_neg hsign.1)
    linarith
  have hr' : rate ≤ scalarStripModeRate k + right :=
    (min_le_right _ _).trans_eq (abs_of_nonneg hsign.2.le)
  have hB := hasDerivAt_scalarStripModePrimitive q.continuous k
  obtain ⟨C, hC, hu⟩ := exists_scalarExp_firstJet_decay_of_affineTails B b hB hl' hr'
    (fun _ hs ↦ scalarStripModePrimitive_left q.continuous k hleft hs)
    (fun _ hs ↦ scalarStripModePrimitive_right q.continuous k hright hs)
    (fun s hs ↦ congrArg (scalarStripModeRate k + ·) (hleft s hs))
    (fun s hs ↦ congrArg (scalarStripModeRate k + ·) (hright s hs))
  obtain ⟨x, hRaw, hOp⟩ := exists_scalarStripMode_of_exp_decay (lt_min hl hr) hC k u
    (contDiff_scalarStripModePrimitive hq k).neg.exp hu 4 (by norm_num)
  have hx : scalarStripOperator q δ 4 x = 0 := by
    apply Lp.ext
    filter_upwards [hOp q, Lp.coeFn_zero ℂ 4 μStrip] with z hz h0
    have hu' : deriv u z.1 = Real.exp (-B z.1) * (-b z.1) := (hB z.1).neg.exp.deriv
    have hEq : deriv u z.1 + (scalarStripModeRate k + q z.1) * u z.1 = 0 := by
      rw [hu']
      simp only [b, scalarStripModePotential, u]
      ring
    rw [hz, hEq]
    simpa only [Complex.ofReal_zero, zero_mul, smul_zero, Pi.zero_apply] using h0.symm
  refine ⟨⟨x, hx⟩, ?_⟩
  filter_upwards [stripSobolevValue_ae δ hδ P 4 x, hRaw] with z hv hr
  rw [hv, hr]
  simp only [stripJet, Prod.smul_mk, smul_smul]
  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

/-- The actual weighted native kernel has dimension equal to the number of
integer modes with the two forward decay signs. -/
theorem finrank_ker_scalarStripOperator
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {δ R left right : ℝ} (hδ : 0 ≤ δ)
    (hleft : ∀ s ≤ -R, q s = left) (hright : ∀ s ≥ R, q s = right)
    (hLeftGap : ∀ k : ℤ, δ < |scalarStripModeRate k + left|)
    (hRightGap : ∀ k : ℤ, δ < |scalarStripModeRate k + right|) :
    Module.finrank ℝ (scalarStripOperator q δ 4).ker = Nat.card (scalarStripForwardModes left right) := by
  classical
  let I := scalarStripForwardModes left right
  let : Fintype I := (finite_scalarStripForwardModes left right).fintype
  let D := scalarStripOperator q δ 4
  let V := stripSobolevValue δ hδ P 4
  let read : D.ker →ₗ[ℝ] Lp ℂ 4 μStrip := V.toLinearMap.comp D.ker.subtype
  have hRead : Injective read := (stripSobolevValue_injective δ hδ P 4).comp Subtype.val_injective
  have hVec (i : I) := exists_scalarStripKernel_mode_state q hq hδ hleft hright i.property
    (hLeftGap i.val) (hRightGap i.val)
  choose v hv using hVec
  let profile (k : I) := scalarExpClass (fun s ↦ -scalarStripModePrimitive q k.val s)
    (contDiff_scalarStripModePrimitive hq k.val).continuous.neg
  have hProfile (k : I) : profile k ≠ 0 := scalarExpClass_ne_zero _
  have hMode (j : I) (k : ℤ) : scalarStripModeReadout k (read (v j)) =
      if k = j.val then profile j else 0 := by
    apply AEEqFun.ext
    refine (scalarStripModeReadout_ae k (read (v j))).trans
      ((scalarStripModeSlice_congr_ae (hv j) k).trans ?_)
    rw [show scalarStripModeSlice k (scalarStripModeField j.val
      (fun s ↦ Real.exp (-scalarStripModePrimitive q j.val s))) = (fun s ↦
        if k = j.val then Real.exp (-scalarStripModePrimitive q j.val s) else 0)
      from funext (scalarStripModeSlice_modeField k j.val _)]
    by_cases h : k = j.val
    · have hp : (profile j : ℝ → ℝ) =ᵐ[volume]
          (fun s ↦ Real.exp (-scalarStripModePrimitive q j.val s)) :=
        scalarExpClass_ae (B := fun s ↦ -scalarStripModePrimitive q j.val s)
          (contDiff_scalarStripModePrimitive hq j.val).continuous.neg
      simpa only [h, ite_true] using hp.symm
    · filter_upwards [show ((0 : Longitudinal) : ℝ → ℝ) =ᵐ[volume] 0 from AEEqFun.coeFn_zero] with s hs
      simpa only [ite_eq_right h, Pi.zero_apply] using hs.symm
  have hIn (x : D.ker) (k : I) : ∃ a : ℝ, scalarStripModeReadout k.val (read x) = a • profile k := by
    obtain ⟨a, ha⟩ := scalarStripKernel_mode_solution q hq hδ x k.val
    refine ⟨a, AEEqFun.ext ?_⟩
    filter_upwards [scalarStripModeReadout_ae k.val (read x), ha,
      scalarExpClass_ae (contDiff_scalarStripModePrimitive hq k.val).continuous.neg,
      AEEqFun.coeFn_smul a (profile k)] with s hs ht hp hsm
    rw [hs, hsm, Pi.smul_apply, smul_eq_mul]
    change scalarStripModeSlice k.val (V x.val) s = a * profile k s
    change profile k s = _ at hp
    rw [ht, hp, Pi.neg_apply, mul_comm]
  have hOut (x : D.ker) (k : ℤ) (hk : k ∉ I) : scalarStripModeReadout k (read x) = 0 := by
    obtain ⟨a, ha⟩ := scalarStripKernel_mode_solution q hq hδ x k
    have hl : scalarStripModeRate k + left ≠ 0 := fun he ↦ by
      have h := hLeftGap k
      rw [he, abs_zero] at h
      exact h.not_ge hδ
    have hr : scalarStripModeRate k + right ≠ 0 := fun he ↦ by
      have h := hRightGap k
      rw [he, abs_zero] at h
      exact h.not_ge hδ
    have hgrowth : Tendsto (fun s ↦ -scalarStripModePrimitive q k s) atBot atTop ∨
        Tendsto (fun s ↦ -scalarStripModePrimitive q k s) atTop atTop := by
      by_cases h : scalarStripModeRate k + left < 0
      · right
        apply tendsto_neg_primitive_atTop q.continuous k hright (lt_of_le_of_ne ?_ hr)
        exact le_of_not_gt fun hp ↦ hk ⟨h, hp⟩
      · left
        exact tendsto_neg_primitive_atBot q.continuous k hleft (lt_of_le_of_ne (le_of_not_gt h) hl.symm)
    have hzero := scalarStripModeSlice_coeff_eq_zero_of_growth (by norm_num) (Lp.memLp (read x)) k ha hgrowth
    apply AEEqFun.ext
    filter_upwards [scalarStripModeReadout_ae k (read x), ha,
      show ((0 : Longitudinal) : ℝ → ℝ) =ᵐ[volume] 0 from AEEqFun.coeFn_zero] with s hs ht hz
    rw [hs, hz]
    change scalarStripModeSlice k (V x.val) s = 0
    rw [ht, hzero, mul_zero]
  rw [Nat.card_eq_fintype_card]
  exact finrank_eq_card_of_scalarStripModes read hRead v profile hProfile hMode hIn hOut

end JainFirst.Native.StripAnalysis


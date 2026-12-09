module

public import JainFirst.Native.StripAnalysis.StripScalarReverseStates
public import JainFirst.Native.StripAnalysis.StripScalarKernelCount
import all JainFirst.Native.StripAnalysis.StripScalarKernelCount

/-! Count the actual reverse modes in the cokernel of the native W¹⁴ strip operator. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Longitudinal" => (ℝ →ₘ[(volume : Measure ℝ)] ℝ)
local notation "pDual" => ENNReal.ofReal (4 / 3)
local notation "DualLp" => Lp ℂ pDual μStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ pDual) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

private theorem scalarStripAnnihilator_mode_solution
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) (δ : ℝ)
    (η : scalarStripDualAnnihilator q δ) (k : ℤ) :
    ∃ c : ℝ, scalarStripModeSlice k η.val =ᵐ[volume]
      fun s ↦ Real.exp (scalarStripReverseExponent q δ k s) * c := by
  let B := scalarStripModePrimitive q k
  let b := scalarStripModePotential q k
  let v (s : ℝ) := Real.exp (δ * |s|) * scalarStripModeSlice k η.val s
  have hloc : LocallyIntegrable v :=
    (locallyIntegrable_scalarStripModeSlice (show 1 ≤ pDual from Fact.out) (Lp.memLp η.val) k).continuous_mul
      (continuous_const.mul continuous_abs).rexp
  obtain ⟨c, hc⟩ := exists_ae_eq_scalarTrajectory_of_weak v (-B) (-b) hloc
    (contDiff_scalarStripModePrimitive hq k).neg
    (fun s ↦ (hasDerivAt_scalarStripModePrimitive q.continuous k s).neg) (by
      intro φ hφ hφC
      simpa only [v, b, scalarStripModePotential, Pi.neg_apply, neg_mul, sub_neg_eq_add] using
        scalarStripAnnihilator_mode_weak q δ η.val
          ((mem_scalarStripDualAnnihilator q δ η.val).1 η.property) k φ hφ hφC)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with s hs
  have hE : Real.exp (-δ * |s|) * Real.exp (δ * |s|) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  simp only [v, Pi.neg_apply, neg_neg] at hs
  calc
    scalarStripModeSlice k η.val s = Real.exp (-δ * |s|) * v s := by
      dsimp only [v]
      rw [← mul_assoc, hE, one_mul]
    _ = Real.exp (scalarStripReverseExponent q δ k s) * c := by
      change Real.exp (-δ * |s|) * (Real.exp (δ * |s|) * scalarStripModeSlice k η.val s) = _
      rw [hs, ← mul_assoc, ← Real.exp_add, scalarStripReverseExponent]
      congr 2
      dsimp only [B]
      ring

private theorem tendsto_reverseExponent_atBot {q : ℝ → ℝ} (hq : Continuous q) (k : ℤ)
    {δ R left : ℝ} (hR : 0 ≤ R) (hleft : ∀ s ≤ -R, q s = left)
    (h : scalarStripModeRate k + left + δ < 0) :
    Tendsto (scalarStripReverseExponent q δ k) atBot atTop := by
  have hl := (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot).const_mul_atBot_of_neg h
  have hA := hl.atTop_add (tendsto_const_nhds (x := scalarStripModePrimitive q k (-R) +
    R * (scalarStripModeRate k + left)))
  apply hA.congr'
  filter_upwards [eventually_le_atBot (-R)] with s hs
  rw [scalarStripReverseExponent, scalarStripModePrimitive_left hq k hleft hs, id_eq,
    abs_of_nonpos (hs.trans (neg_nonpos.mpr hR))]
  ring

private theorem tendsto_reverseExponent_atTop {q : ℝ → ℝ} (hq : Continuous q) (k : ℤ)
    {δ R right : ℝ} (hR : 0 ≤ R) (hright : ∀ s ≥ R, q s = right)
    (h : 0 < scalarStripModeRate k + right - δ) :
    Tendsto (scalarStripReverseExponent q δ k) atTop atTop := by
  have hl := (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_mul_atTop h
  have hA := hl.atTop_add (tendsto_const_nhds (x := scalarStripModePrimitive q k R -
    R * (scalarStripModeRate k + right)))
  apply hA.congr'
  filter_upwards [eventually_ge_atTop R] with s hs
  rw [scalarStripReverseExponent, scalarStripModePrimitive_right hq k hright hs, id_eq,
    abs_of_nonneg (hR.trans hs)]
  ring

/-- The actual (L^{4/3}) annihilator has dimension equal to the number of
integer modes with the two reverse decay signs. -/
theorem finrank_dualAnnihilator_scalarStripOperator
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {δ R left right : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hleft : ∀ s ≤ -R, q s = left) (hright : ∀ s ≥ R, q s = right)
    (hLeftGap : ∀ k : ℤ, δ < |scalarStripModeRate k + left|)
    (hRightGap : ∀ k : ℤ, δ < |scalarStripModeRate k + right|) :
    Module.finrank ℝ (scalarStripDualAnnihilator q δ) = Nat.card (scalarStripReverseModes left right) := by
  classical
  let I := scalarStripReverseModes left right
  let : Fintype I := (finite_scalarStripReverseModes left right).fintype
  let U := scalarStripDualAnnihilator q δ
  let read : U →ₗ[ℝ] DualLp := U.subtype
  have hVec (i : I) := exists_scalarStripReverseMode_annihilator q hq hδ hleft hright i.property
    (hLeftGap i.val) (hRightGap i.val)
  choose v hv using hVec
  let profile (k : I) : Longitudinal := scalarExpClass (scalarStripReverseExponent q δ k.val)
    (continuous_scalarStripReverseExponent hq δ k.val)
  have hProfile (k : I) : profile k ≠ 0 := scalarExpClass_ne_zero _
  have hMode (j : I) (k : ℤ) : scalarStripModeReadout k (read (v j)) =
      if k = j.val then profile j else 0 := by
    apply AEEqFun.ext
    refine (scalarStripModeReadout_ae k (read (v j))).trans
      ((scalarStripModeSlice_congr_ae (hv j) k).trans ?_)
    rw [show scalarStripModeSlice k (scalarStripModeField j.val
      (fun s ↦ Real.exp (scalarStripReverseExponent q δ j.val s))) = (fun s ↦
        if k = j.val then Real.exp (scalarStripReverseExponent q δ j.val s) else 0)
      from funext (scalarStripModeSlice_modeField k j.val _)]
    by_cases h : k = j.val
    · simpa only [h, ite_true] using (scalarExpClass_ae
        (continuous_scalarStripReverseExponent hq δ j.val)).symm
    · filter_upwards [show ((0 : Longitudinal) : ℝ → ℝ) =ᵐ[volume] 0 from AEEqFun.coeFn_zero] with s hs
      simpa only [ite_eq_right h, Pi.zero_apply] using hs.symm
  have hIn (x : U) (k : I) : ∃ a : ℝ, scalarStripModeReadout k.val (read x) = a • profile k := by
    obtain ⟨a, ha⟩ := scalarStripAnnihilator_mode_solution q hq δ x k.val
    refine ⟨a, AEEqFun.ext ?_⟩
    filter_upwards [scalarStripModeReadout_ae k.val (read x), ha,
      scalarExpClass_ae (continuous_scalarStripReverseExponent hq δ k.val),
      AEEqFun.coeFn_smul a (profile k)] with s hs ht hp hsm
    rw [hs, hsm, Pi.smul_apply, smul_eq_mul]
    change scalarStripModeSlice k.val x.val s = a * profile k s
    change profile k s = _ at hp
    rw [ht, hp, mul_comm]
  have hOut (x : U) (k : ℤ) (hk : k ∉ I) : scalarStripModeReadout k (read x) = 0 := by
    obtain ⟨a, ha⟩ := scalarStripAnnihilator_mode_solution q hq δ x k
    have hl := hLeftGap k
    have hr := hRightGap k
    have hgrowth : Tendsto (scalarStripReverseExponent q δ k) atBot atTop ∨
        Tendsto (scalarStripReverseExponent q δ k) atTop atTop := by
      by_cases h : 0 < scalarStripModeRate k + left
      · right
        have hr0 : 0 ≤ scalarStripModeRate k + right := le_of_not_gt fun hr' ↦ hk ⟨hr', h⟩
        rw [abs_of_nonneg hr0] at hr
        exact tendsto_reverseExponent_atTop q.continuous k hR hright (by linarith)
      · left
        rw [abs_of_nonpos (le_of_not_gt h)] at hl
        exact tendsto_reverseExponent_atBot q.continuous k hR hleft (by linarith)
    have hzero := scalarStripModeSlice_coeff_eq_zero_of_growth (show 1 ≤ pDual from Fact.out)
      (Lp.memLp (read x)) k ha hgrowth
    apply AEEqFun.ext
    filter_upwards [scalarStripModeReadout_ae k (read x), ha,
      show ((0 : Longitudinal) : ℝ → ℝ) =ᵐ[volume] 0 from AEEqFun.coeFn_zero] with s hs ht hz
    rw [hs, hz]
    change scalarStripModeSlice k x.val s = 0
    rw [ht, hzero, mul_zero]
  rw [Nat.card_eq_fintype_card]
  exact finrank_eq_card_of_scalarStripModes read Subtype.val_injective v profile hProfile hMode hIn hOut

end JainFirst.Native.StripAnalysis


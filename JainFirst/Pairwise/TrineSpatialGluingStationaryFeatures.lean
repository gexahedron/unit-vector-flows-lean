module

public import JainFirst.Pairwise.TrineSpatialGluingNonlinearBackground
public import JainFirst.Pairwise.TrineSpatialGluingStationaryComparison
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearBackground
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Exact zero defects on the compact stationary feature family

The compact family includes both boundary times and independent values
of the cutoff and its derivative. Interior covariance extends to the
boundary times by continuity, without using an ambient derivative of
the clipped time parameter at either endpoint.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

open JainFirst.Pairwise.TrineGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Point" => (ℝ × ℝ)
local notation "Feature" => (X × Y × ℝ)
local notation "Endo" => (E →L[ℝ] E)
local notation "Width" => Icc (0 : ℝ) 1
local notation "dt" => ContinuousLinearMap.snd ℝ ℝ ℝ
local notation "ds" => ContinuousLinearMap.fst ℝ ℝ ℝ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- The ideal first jet varies continuously through both boundary times. -/
theorem continuous_movingFrameStationaryFeatureJet_time
    (l : ℝ → X) (r : ℝ → Y) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (β α : ℝ) :
    Continuous (fun t ↦ movingFrameStationaryFeatureJet l r (t,β,α)) := by
  have hd : Continuous (fun t ↦ (fderiv ℝ l t).comp dt) :=
    (hl.continuous_fderiv (by simp)).clm_comp continuous_const
  have he : Continuous (fun t ↦ (fderiv ℝ r t).comp dt) :=
    (hr.continuous_fderiv (by simp)).clm_comp continuous_const
  have h₁ := hl.continuous.prodMk (hr.continuous.prodMk (continuous_const (y := β)))
  have h₂ : Continuous (fun t ↦ ((fderiv ℝ r t).comp dt).prod (α • ds)) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (he.prodMk continuous_const)
  have h₃ : Continuous (fun t ↦ ((fderiv ℝ l t).comp dt).prod
      (((fderiv ℝ r t).comp dt).prod (α • ds))) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hd.prodMk h₂)
  exact h₁.prodMk h₃

/-- Every stationary feature jet has zero comparison defect, including
at the two boundary times and for arbitrary cutoff derivative. -/
theorem compactSpliceStationaryDefect_movingFrameFeature_eq_zero
    (Φ : Feature × E → E) (J : E → Endo)
    (l : ℝ → X) (r : ℝ → Y) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (hJ : ContDiffAt ℝ ∞ J 0) (β α : ℝ)
    (hΦ : ∀ t ∈ Width, ContDiffAt ℝ ∞ Φ ((l t,r t,β),0))
    (hInv : ∀ t ∈ Width, (fiberDerivative Φ ((l t,r t,β),0)).IsInvertible)
    (hZero : ∀ t ∈ Width, ∀ b : ℝ, Φ ((l t,r t,b),0) = 0) :
    ∀ t ∈ Width, compactSpliceStationaryDefect Φ J
      (movingFrameStationaryFeatureJet l r (t,β,α)) = 0 := by
  let k := fun t ↦ movingFrameStationaryFeatureJet l r (t,β,α)
  have hk : Continuous k := continuous_movingFrameStationaryFeatureJet_time l r hl hr β α
  have hInterior : ∀ t ∈ Ioo (0 : ℝ) 1, compactSpliceStationaryDefect Φ J (k t) = 0 := by
    intro t ht
    let q (z : Point) : Feature := (l z.2,r z.2,β + α*z.1)
    have hq : ContDiff ℝ ∞ q := (hl.comp contDiff_snd).prodMk
      ((hr.comp contDiff_snd).prodMk (contDiff_const.add (contDiff_const.mul contDiff_fst)))
    have hCenter : q (0,t) = (l t,r t,β) := by simp [q]
    have hDerivative : fderiv ℝ q (0,t) =
        ((fderiv ℝ l t).comp dt).prod (((fderiv ℝ r t).comp dt).prod (α • ds)) := by
      have hL := (hl.differentiable (by simp) t).hasFDerivAt.comp ((0 : ℝ),t) (dt).hasFDerivAt
      have hR := (hr.differentiable (by simp) t).hasFDerivAt.comp ((0 : ℝ),t) (dt).hasFDerivAt
      have hB := (((ds).hasFDerivAt (x := ((0 : ℝ),t))).const_smul α).const_add β
      simpa only [q,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
        ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd'] using
        (hL.prodMk (hR.prodMk hB)).fderiv
    have hJet : (q (0,t),fderiv ℝ q (0,t)) = k t := by
      rw [hCenter,hDerivative]
      rfl
    have hZeroNear : (fun z : Point ↦ Φ (q z,0)) =ᶠ[𝓝 (0,t)] fun _ ↦ 0 := by
      have hNear : ∀ᶠ z : Point in 𝓝 (0,t), z.2 ∈ Ioo (0 : ℝ) 1 :=
        continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
      filter_upwards [hNear] with z hz
      exact hZero z.2 (Ioo_subset_Icc_self hz) (β + α*z.1)
    rw [← hJet]
    exact compactSpliceStationaryDefect_eq_zero Φ J q (0,t)
      (hCenter.symm ▸ hΦ t (Ioo_subset_Icc_self ht)) hJ hq.contDiffAt hZeroNear
      (hCenter.symm ▸ hInv t (Ioo_subset_Icc_self ht))
  intro t ht
  have hC : ContinuousAt (fun s ↦ compactSpliceStationaryDefect Φ J (k s)) t := by
    have hJ' : ContDiffAt ℝ ∞ J (Φ ((k t).1,0)) := by
      change ContDiffAt ℝ ∞ J (Φ ((l t,r t,β),0))
      rw [hZero t ht β]
      exact hJ
    exact (contDiffAt_compactSpliceStationaryDefect Φ J (b := k t) (hΦ t ht)
      hJ' (hInv t ht)).continuousAt.comp hk.continuousAt
  exact (hC.continuousWithinAt (s := Ioo (0 : ℝ) 1)).eq_const_of_mem_closure
    (by simpa only [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] using ht) hInterior

/-- The entire compact stationary family has zero defect, with both
boundary times and the independent cutoff parameters retained. -/
theorem compactSpliceStationaryDefect_eq_zero_on_movingFrameStationaryFeatureSet
    (Φ : Feature × E → E) (J : E → Endo)
    (l : ℝ → X) (r : ℝ → Y) (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (hJ : ContDiffAt ℝ ∞ J 0)
    (hReg : ∀ a ∈ movingFrameStationaryFeatureSet l r,
      ContDiffAt ℝ ∞ Φ (a.1,0) ∧ (fiberDerivative Φ (a.1,0)).IsInvertible)
    (hZero : ∀ t ∈ Width, ∀ b : ℝ, Φ ((l t,r t,b),0) = 0) :
    ∀ a ∈ movingFrameStationaryFeatureSet l r,
      compactSpliceStationaryDefect Φ J a = 0 := by
  rintro a ⟨⟨t,β,α⟩,hp,rfl⟩
  have hMem (s : ℝ) (hs : s ∈ Width) :
      movingFrameStationaryFeatureJet l r (s,β,α) ∈ movingFrameStationaryFeatureSet l r :=
    ⟨(s,β,α),⟨hs,hp.2.1,hp.2.2⟩,rfl⟩
  exact compactSpliceStationaryDefect_movingFrameFeature_eq_zero Φ J l r hl hr hJ β α
    (fun s hs ↦ (hReg _ (hMem s hs)).1) (fun s hs ↦ (hReg _ (hMem s hs)).2)
    hZero t hp.1

end JainFirst.Floer.V4

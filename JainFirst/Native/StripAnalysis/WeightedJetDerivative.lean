module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.Analysis.StripExponentialLp
public import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# Differentiation in the literal weighted strip completion

The parameter derivative of each of the three ordinary jet slots is
controlled by one two-ended exponential bound. A scalar mean value
estimate and dominated convergence give the actual Banach derivative.
Closedness of the original jet carrier supplies its membership.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "W" => StripW1p δ planes p
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- A physical strip family whose unweighted slots have uniformly
faster-decaying parameter derivatives is differentiable in the original
Banach space. Its derivative has the exact weighted slot representative. -/
theorem exists_hasDerivAt_of_uniform_exp_stripJet_derivative (hp : p ≠ ⊤)
    {rate C R : ℝ} (hRate : δ < rate) (hC : 0 ≤ C) (hR : 0 < R)
    (f : ℝ → W) (J J' : ℝ → Point → Jet)
    (hJets : ∀ᶠ r in 𝓝 (0 : ℝ), ((f r).val : Point → Jet) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • J r z)
    (hDiff : ∀ z ∈ Floer.openStrip, ∀ r ∈ ball (0 : ℝ) R, HasDerivAt (fun a ↦ J a z) (J' r z) r)
    (hCont : ContinuousOn (J' 0) Floer.openStrip)
    (hBound : ∀ z ∈ Floer.openStrip, ∀ r ∈ ball (0 : ℝ) R,
      ‖J' r z‖ ≤ C * Real.exp (-(rate * |z.1|))) :
    ∃ orbit : W, HasDerivAt f orbit 0 ∧
      (orbit.val : Point → Jet) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • J' 0 z := by
  let w (z : Point) := Real.exp (δ * |z.1|)
  let K (r : ℝ) (z : Point) := w z • J r z
  let D (r : ℝ) (z : Point) := w z • J' r z
  let g := D 0
  let M (z : Point) := C * Real.exp (-((rate - δ) * |z.1|))
  let q (r : ℝ) : W := r⁻¹ • (f r - f 0)
  let Q (r : ℝ) (z : Point) := r⁻¹ • (K r z - K 0 z)
  let l : Filter ℝ := 𝓝[≠] 0
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hZero : (0 : ℝ) ∈ ball (0 : ℝ) R := mem_ball_self hR
  have hDeriv (z : Point) (hz : z ∈ Floer.openStrip) (r : ℝ) (hr : r ∈ ball (0 : ℝ) R) :
      HasDerivAt (fun a ↦ K a z) (D r z) r := (hDiff z hz r hr).const_smul (w z)
  have hDBound (z : Point) (hz : z ∈ Floer.openStrip) (r : ℝ) (hr : r ∈ ball (0 : ℝ) R) :
      ‖D r z‖ ≤ M z := by
    have heq : δ * |z.1| + -(rate * |z.1|) = -((rate - δ) * |z.1|) := by ring
    calc
      ‖D r z‖ = w z * ‖J' r z‖ := by
        rw [show D r z = w z • J' r z from rfl, norm_smul,
          Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ w z * (C * Real.exp (-(rate * |z.1|))) :=
        mul_le_mul_of_nonneg_left (hBound z hz r hr) (Real.exp_pos _).le
      _ = M z := by
        dsimp only [w, M]
        rw [mul_left_comm (Real.exp (δ * |z.1|)) C, ← Real.exp_add, heq]
  have hMnonneg (z : Point) : 0 ≤ M z := mul_nonneg hC (Real.exp_pos _).le
  have hM : MemLp M p ν := (memLp_exp_neg_mul_abs_strip (sub_pos.mpr hRate) p).const_mul C
  have hWcont : Continuous w := (continuous_const.mul (continuous_abs.comp continuous_fst)).rexp
  have hgMeas : AEStronglyMeasurable g ν :=
    (hWcont.continuousOn.smul hCont).aestronglyMeasurable hOpen.measurableSet
  have hg : MemLp g p ν := memLp_strip_of_exp_bound hgMeas (sub_pos.mpr hRate)
    (fun z hz ↦ hDBound z hz 0 hZero) p
  let gL := hg.toLp g
  have h0mem : (0 : ℝ) ∈ {r : ℝ | ((f r).val : Point → Jet) =ᵐ[ν] K r} :=
    mem_of_mem_nhds (show {r : ℝ | ((f r).val : Point → Jet) =ᵐ[ν] K r} ∈ 𝓝 (0 : ℝ) from hJets)
  have hJ₀ : ((f 0).val : Point → Jet) =ᵐ[ν] K 0 := h0mem
  have hQcoe : ∀ᶠ r in l, ((q r).val : Point → Jet) =ᵐ[ν] Q r := by
    filter_upwards [hJets.filter_mono nhdsWithin_le_nhds] with r hr
    filter_upwards [Lp.coeFn_smul (r⁻¹ : ℝ) ((f r).val - (f 0).val),
      Lp.coeFn_sub (f r).val (f 0).val, hr, hJ₀] with z hs hsub hJr hz₀
    change ((r⁻¹ • ((f r).val - (f 0).val) : Lp Jet p ν) : Point → Jet) z = Q r z
    rw [hs]
    change r⁻¹ • (⇑((f r).val - (f 0).val) z) = Q r z
    rw [hsub]
    change r⁻¹ • ((f r).val z - (f 0).val z) = Q r z
    rw [hJr, hz₀]
  have hQmeas : ∀ᶠ r in l, AEStronglyMeasurable (Q r) ν :=
    hQcoe.mono fun r hr ↦ (Lp.aestronglyMeasurable (q r).val).congr hr
  have hQbound (z : Point) (hz : z ∈ Floer.openStrip) {r : ℝ} (hr : r ∈ ball (0 : ℝ) R) (hr₀ : r ≠ 0) :
      ‖Q r z‖ ≤ M z := by
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun a ha ↦ (hDeriv z hz a ha).hasDerivWithinAt) (hDBound z hz) (convex_ball _ _) hZero hr
    rw [sub_zero] at hb
    calc
      ‖Q r z‖ = ‖r‖⁻¹ * ‖K r z - K 0 z‖ := by rw [show Q r z = _ from rfl, norm_smul, norm_inv]
      _ ≤ ‖r‖⁻¹ * (M z * ‖r‖) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = M z := by rw [mul_left_comm (‖r‖⁻¹) (M z), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr₀), mul_one]
  have hNear : ∀ᶠ r in l, r ∈ ball (0 : ℝ) R := nhdsWithin_le_nhds (ball_mem_nhds 0 hR)
  have hNonzero : ∀ᶠ r in l, r ≠ 0 := eventually_mem_nhdsWithin
  have hBD : ∀ᶠ r in l, ∀ᵐ z ∂ν, ‖Q r z - g z‖ₑ ≤ (2 : ℝ≥0) * ‖M z‖ₑ := by
    filter_upwards [hNear, hNonzero] with r hr hne
    filter_upwards [ae_restrict_mem hOpen.measurableSet] with z hz
    have hMnorm : ‖M z‖ = M z := Real.norm_of_nonneg (hMnonneg z)
    calc
      ‖Q r z - g z‖ₑ ≤ ‖Q r z‖ₑ + ‖g z‖ₑ := eNorm_sub_le
      _ ≤ (2 : ℝ≥0) * ‖M z‖ₑ := by
        rw [ENNReal.coe_ofNat, two_mul]
        have hq : ‖Q r z‖ ≤ ‖M z‖ := by rw [hMnorm]; exact hQbound z hz hr hne
        have hg0 : ‖g z‖ ≤ ‖M z‖ := by rw [hMnorm]; exact hDBound z hz 0 hZero
        exact add_le_add (eNorm_le_iff_norm_le.2 hq) (eNorm_le_iff_norm_le.2 hg0)
  have hLim : ∀ᵐ z ∂ν, Tendsto (fun r ↦ Q r z) l (𝓝 (g z)) := by
    filter_upwards [ae_restrict_mem hOpen.measurableSet] with z hz
    simpa only [Q, zero_add] using (hDeriv z hz 0 hZero).tendsto_slope_zero
  have hSem := tendsto_eLpNorm_sub_of_ae_tendsto (C := 2) hp hQmeas hM hBD hLim
  have hLp : Tendsto (fun r ↦ (q r).val) l (𝓝 gL) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact hSem.congr' (hQcoe.mono fun r h ↦ eLpNorm_congr_ae (h.sub hg.coeFn_toLp).symm)
  have hW : gL ∈ StripW1p δ planes p := (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hLp
    (Eventually.of_forall fun r ↦ (q r).property)
  let orbit : W := ⟨gL, hW⟩
  refine ⟨orbit, hasDerivAt_iff_tendsto_slope_zero.2 ?_, hg.coeFn_toLp⟩
  have hSub : Tendsto q l (𝓝 orbit) := tendsto_subtype_rng.2 hLp
  simpa only [q, zero_add] using hSub

end JainFirst.Native.StripAnalysis


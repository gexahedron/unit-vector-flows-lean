module

public import JainFirst.Native.StripAnalysis.SquareIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space
import all JainFirst.Floer.V4.PinnedEnds

/-!
# Quantitative L2 control at the original positive strip weight

The inverse of the growing exponential weight belongs to L4 on the whole
infinite strip. Holder therefore gives a fixed norm bound from the original
weighted L4 jet to its unweighted L2 jet. The constant precedes the boundary
planes and the correction. In particular it remains fixed as the neck and
the retained trace planes vary.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

section General

variable {α V : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The quantitative form of the same Holder estimate used by the existing
finite-energy proof. Both factors are in the original L4 spaces. -/
theorem lpNorm_smul_four_four_two
    {a : α → ℝ} {f : α → V} (ha : MemLp a 4 μ) (hf : MemLp f 4 μ) :
    lpNorm (fun z ↦ a z • f z) 2 μ ≤ lpNorm a 4 μ * lpNorm f 4 μ := by
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := 4) (q := 4) (r := 2) (fun (x : ℝ) (y : V) ↦ x • y) 1
    (continuous_fst.smul continuous_snd) ha.aestronglyMeasurable hf.aestronglyMeasurable
    (ae_of_all _ fun z ↦ by
      simpa only [NNReal.coe_one, one_mul] using
        (le_of_eq (norm_smul (a z) (f z))))
  simp only [ENNReal.coe_one, one_mul] at h
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ha.eLpNorm_ne_top hf.eLpNorm_ne_top) h
  simpa only [ENNReal.toReal_mul, toReal_eLpNorm] using hr

omit [NormedSpace ℝ V] in
/-- A squared-norm integral is the square of the real L2 norm, without
requiring an inner product on the vector-valued fibre. -/
theorem integral_sq_norm_eq_lpNorm_sq {f : α → V} (hf : MemLp f 2 μ) :
    (∫ z, ‖f z‖ ^ 2 ∂μ) = (lpNorm f 2 μ) ^ 2 := by
  let g : Lp ℝ 2 μ := hf.norm.toLp (fun z ↦ ‖f z‖)
  have hg : (g : α → ℝ) =ᵐ[μ] fun z ↦ ‖f z‖ := hf.norm.coeFn_toLp
  have hnorm : ‖g‖ = lpNorm f 2 μ := by
    rw [Lp.norm_toLp]
    exact congrArg ENNReal.toReal (eLpNorm_norm f hf.aestronglyMeasurable)
  calc
    (∫ z, ‖f z‖ ^ 2 ∂μ) = ∫ z, (g z) ^ 2 ∂μ :=
      integral_congr_ae (hg.mono fun _ h ↦
        (congrArg (fun t : ℝ ↦ t ^ 2) h).symm)
    _ = inner ℝ g g := by
      rw [L2.inner_def]
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
    _ = (lpNorm f 2 μ) ^ 2 := by rw [hnorm]

end General

section Strip

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The inverse growing weight on the original open strip. -/
theorem inverseWeight_memLp_four {δ : ℝ} (hδ : 0 < δ) :
    MemLp (fun z : Point ↦ Real.exp (-δ * |z.1|)) 4 ν := by
  have h := (JainFirst.StripGluing.memLp_inverse_pinnedEndMultiplier hδ 4).mono_measure
    (Measure.restrict_mono
      (show Floer.openStrip ⊆ univ ×ˢ Icc (0 : ℝ) 1 from
        fun _ hz ↦ ⟨mem_univ _, Ioo_subset_Icc_self hz⟩) le_rfl)
  simpa only [Floer.V4.sobolevEndMultiplier, ← Real.exp_neg, neg_mul] using h

/-- Explicit whole-strip L2 control of the full original raw jet. The
right side uses exactly the supplied StripW1p norm and original weight. -/
theorem unweightedStripJet_lpNorm_le {δ : ℝ} (hδ : 0 < δ)
    (planes : Bool → ℝ → Submodule ℝ V) (b : StripW1p δ planes 4) :
    lpNorm (fun z : Point ↦ Real.exp (-δ * |z.1|) • b.val z) 2 ν ≤
      lpNorm (fun z : Point ↦ Real.exp (-δ * |z.1|)) 4 ν * ‖b‖ := by
  have h := lpNorm_smul_four_four_two (inverseWeight_memLp_four hδ) (Lp.memLp b.val)
  have hn : lpNorm (b.val : Point → V × V × V) 4 ν = ‖b‖ := by
    change (eLpNorm (b.val : Point → V × V × V) 4 ν).toReal = ‖b.val‖
    exact (Lp.norm_def b.val).symm
  simpa only [hn] using h

/-- One positive constant works before every original boundary plane field
and every correction state; no neck-dependent estimate is hidden. -/
theorem exists_unweightedStripJet_lpNorm_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ (planes : Bool → ℝ → Submodule ℝ V)
      (b : StripW1p δ planes 4),
      lpNorm (fun z : Point ↦ Real.exp (-δ * |z.1|) • b.val z) 2 ν ≤ C * ‖b‖ := by
  let C := lpNorm (fun z : Point ↦ Real.exp (-δ * |z.1|)) 4 ν + 1
  refine ⟨C, ?_, fun planes b ↦ ?_⟩
  · exact add_pos_of_nonneg_of_pos lpNorm_nonneg zero_lt_one
  · exact (unweightedStripJet_lpNorm_le hδ planes b).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg b))

/-- Small original weighted norms imply unweighted L2 convergence of the
full jet even when the retained boundary planes vary with the neck. -/
theorem tendsto_unweightedStripJet_lpNorm_zero {δ : ℝ} (hδ : 0 < δ)
    (planes : ℕ → Bool → ℝ → Submodule ℝ V)
    (b : ∀ n, StripW1p δ (planes n) 4)
    (hb : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ lpNorm
      (fun z : Point ↦ Real.exp (-δ * |z.1|) • (b n).val z) 2 ν) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_unweightedStripJet_lpNorm_le (V := V) hδ
  have hlim : Tendsto (fun n ↦ C * ‖b n‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hb.const_mul C
  exact squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ hC (planes n) (b n)) hlim

/-- The integrated square of the actual unweighted jet vanishes. This is
the quantitative input needed for total-energy convergence, beyond mere
per-neck square integrability. -/
theorem tendsto_unweightedStripJet_sq_zero {δ : ℝ} (hδ : 0 < δ)
    (planes : ℕ → Bool → ℝ → Submodule ℝ V)
    (b : ∀ n, StripW1p δ (planes n) 4)
    (hb : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z,
      ‖Real.exp (-δ * |z.1|) • (b n).val z‖ ^ 2 ∂ν) atTop (𝓝 0) := by
  have h := (tendsto_unweightedStripJet_lpNorm_zero hδ planes b hb).pow 2
  simp only [zero_pow two_ne_zero] at h
  have heq (n : ℕ) := integral_sq_norm_eq_lpNorm_sq
    (memLp_unweightedStripJet_two hδ (planes n) (b n))
  simpa only [heq] using h

end Strip

end JainFirst.Unconditional.ContinuationEnergyConvergence

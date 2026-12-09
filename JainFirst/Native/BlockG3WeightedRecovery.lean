module

public import JainFirst.Native.BlockG2SourceWeights
public import JainFirst.Native.BlockG2NativeError
public import JainFirst.GluingSpliceDecay
public import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Topology.UniformSpace.UniformConvergence
import all JainFirst.Native.BlockG2NeckWeights
import all Mathlib.Basic.Real.Basic
import all JainFirst.NativeInterface.V2.Strips

/-!
# Weighted convergence from thick-component convergence and exponential tails

The source neck weight is centred at the two thick components. Splitting at the
neck midpoint and translating each half to its component centre turns its moving
exponential envelope into one fixed integrable envelope. Dominated convergence
then proves convergence in the actual strip `Lᵖ` seminorm, for every finite exponent.
The rounded moving weight follows from the already proved uniform comparison.

The hypotheses concern actual fields, and can in particular be applied to all three
slots of a first jet. No weighted convergence, recovered coordinate, or geometric
surjectivity is assumed. Constructing the difference fields, proving their local
convergence, and obtaining their uniform exponential tails from the strip equation
remain separate geometric steps.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 TauCeti.StripSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.Native.BlockG3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem measurePreserving_add_openStrip (a : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ ↦ z + (a, 0))
      (volume.restrict openStrip) (volume.restrict openStrip) := by
  rw [← BlockG2.stripMeasure_eq_v2]
  exact measurePreserving_add_strip a

private theorem add_mem_openStrip (z : ℝ × ℝ) (a : ℝ) (hz : z ∈ openStrip) :
    z + (a, 0) ∈ openStrip := by
  simpa only [openStrip, mem_ofPred_eq, Prod.snd_add, add_zero] using hz

/-- Local pointwise convergence and a common faster exponential envelope imply
convergence in the literal growing-weight strip `Lᵖ` seminorm. -/
theorem tendsto_eLpNorm_exp_weight_of_exp_bound {p : ℝ≥0∞} (hp : p ≠ ⊤)
    {δ κ : ℝ} (hδκ : δ < κ) (C : ℝ≥0) (f : ℕ → ℝ × ℝ → V)
    (hmeas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict openStrip))
    (hbound : ∀ n z, z ∈ openStrip → ‖f n z‖ ≤ C * Real.exp (-(κ * |z.1|)))
    (hlim : ∀ z ∈ openStrip, Tendsto (fun n ↦ f n z) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun z ↦ Real.exp (δ * |z.1|) • f n z) p
      (volume.restrict openStrip)) atTop (𝓝 0) := by
  let b : ℝ × ℝ → ℝ := fun z ↦ (C : ℝ) • (sobolevEndMultiplier (κ - δ) z)⁻¹
  have hmajor := StripGluing.memLp_inverse_pinnedEndMultiplier (sub_pos.mpr hδκ) p
  rw [BlockG2.stripMeasure_eq_v2] at hmajor
  have hb : MemLp b p (volume.restrict openStrip) := hmajor.const_smul (C : ℝ)
  have hb_norm (z : ℝ × ℝ) : ‖b z‖ = C * Real.exp (-((κ - δ) * |z.1|)) := by
    simp only [b, sobolevEndMultiplier, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg C.coe_nonneg,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_neg]
  have hw : Continuous (fun z : ℝ × ℝ ↦ Real.exp (δ * |z.1|)) := by fun_prop
  have hf (n : ℕ) : AEStronglyMeasurable
      (fun z ↦ Real.exp (δ * |z.1|) • f n z) (volume.restrict openStrip) := by
    exact hw.aestronglyMeasurable.smul (hmeas n)
  have hdom (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      ‖Real.exp (δ * |z.1|) • f n z‖ ≤ ‖b z‖ := by
    rw [hb_norm, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (δ * |z.1|) * (C * Real.exp (-(κ * |z.1|))) :=
        mul_le_mul_of_nonneg_left (hbound n z hz) (Real.exp_nonneg _)
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
  have ht := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) (g := 0) hp
    (Eventually.of_forall hf) hb
    (Eventually.of_forall fun n ↦ by
      filter_upwards [self_mem_ae_restrict (isOpen_Ioo.preimage continuous_snd).measurableSet]
        with z hz
      simpa only [ofReal_norm, Pi.zero_apply, sub_zero, ENNReal.coe_one, one_mul] using
        ENNReal.ofReal_le_ofReal (hdom n z hz))
    (by
      filter_upwards [self_mem_ae_restrict (isOpen_Ioo.preimage continuous_snd).measurableSet]
        with z hz
      simpa only [Pi.zero_apply, smul_zero] using
        (tendsto_const_nhds (x := Real.exp (δ * |z.1|))).smul (hlim z hz))
  simpa only [sub_zero] using ht

private def rightHalf (R : ℝ) (f : ℝ × ℝ → V) : ℝ × ℝ → V :=
  {z | 0 ≤ z.1 + R}.indicator (fun z ↦ f (z + (R, 0)))

private def leftHalf (R : ℝ) (f : ℝ × ℝ → V) : ℝ × ℝ → V :=
  {z | z.1 + -R < 0}.indicator (fun z ↦ f (z + (-R, 0)))

omit [NormedSpace ℝ V] in
private theorem rightHalf_meas (R : ℝ) {f : ℝ × ℝ → V}
    (hf : AEStronglyMeasurable f (volume.restrict openStrip)) :
    AEStronglyMeasurable (rightHalf R f) (volume.restrict openStrip) := by
  exact (hf.comp_measurePreserving (measurePreserving_add_openStrip R)).indicator
    (isClosed_le continuous_const (continuous_fst.add_const R)).measurableSet

omit [NormedSpace ℝ V] in
private theorem leftHalf_meas (R : ℝ) {f : ℝ × ℝ → V}
    (hf : AEStronglyMeasurable f (volume.restrict openStrip)) :
    AEStronglyMeasurable (leftHalf R f) (volume.restrict openStrip) := by
  exact (hf.comp_measurePreserving (measurePreserving_add_openStrip (-R))).indicator
    (isOpen_lt (continuous_fst.add_const (-R)) continuous_const).measurableSet

private theorem sourceNeckExponent_add_right (R s : ℝ) (h : 0 ≤ s + R) :
    BlockG2.sourceNeckExponent R (s + R) = |s| := by
  rw [BlockG2.sourceNeckExponent, abs_of_nonneg h, add_sub_cancel_right]

private theorem sourceNeckExponent_add_left (R s : ℝ) (h : s + -R < 0) :
    BlockG2.sourceNeckExponent R (s + -R) = |s| := by
  rw [BlockG2.sourceNeckExponent, abs_of_neg h,
    show -(s + -R) - R = -s by ring, abs_neg]

/-- Two translated thick-component limits and a uniform exponential bound in the
actual source neck distance force convergence in its moving weighted `Lᵖ` norm.
The pointwise thick limits follow, in particular, from local uniform `C¹` convergence
when `f` is the full first-jet difference. -/
theorem tendsto_eLpNorm_sourceNeckWeight_of_thick_convergence
    {p : ℝ≥0∞} (hp : p ≠ ⊤) (hpone : 1 ≤ p) {δ κ : ℝ} (hδκ : δ < κ)
    (C : ℝ≥0) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (f : ℕ → ℝ × ℝ → V)
    (hmeas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict openStrip))
    (hbound : ∀ n z, z ∈ openStrip →
      ‖f n z‖ ≤ C * Real.exp (-(κ * BlockG2.sourceNeckExponent (R n) z.1)))
    (hplus : ∀ z ∈ openStrip,
      Tendsto (fun n ↦ f n (z + (R n, 0))) atTop (𝓝 0))
    (hminus : ∀ z ∈ openStrip,
      Tendsto (fun n ↦ f n (z + (-R n, 0))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm
      (fun z ↦ Real.exp (δ * BlockG2.sourceNeckExponent (R n) z.1) • f n z)
      p (volume.restrict openStrip)) atTop (𝓝 0) := by
  have hright_bound (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      ‖rightHalf (R n) (f n) z‖ ≤ C * Real.exp (-(κ * |z.1|)) := by
    by_cases hs : 0 ≤ z.1 + R n
    · rw [rightHalf, indicator_of_mem
        (show z ∈ {z : ℝ × ℝ | 0 ≤ z.1 + R n} from hs)]
      have hb := hbound n (z + (R n, 0)) (add_mem_openStrip z (R n) hz)
      simpa only [Prod.fst_add, sourceNeckExponent_add_right (R n) z.1 hs] using hb
    · simp only [rightHalf, indicator_of_notMem
        (show z ∉ {z : ℝ × ℝ | 0 ≤ z.1 + R n} from hs), norm_zero]
      positivity
  have hleft_bound (n : ℕ) (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      ‖leftHalf (R n) (f n) z‖ ≤ C * Real.exp (-(κ * |z.1|)) := by
    by_cases hs : z.1 + -R n < 0
    · rw [leftHalf, indicator_of_mem
        (show z ∈ {z : ℝ × ℝ | z.1 + -R n < 0} from hs)]
      have hb := hbound n (z + (-R n, 0)) (add_mem_openStrip z (-R n) hz)
      simpa only [Prod.fst_add, sourceNeckExponent_add_left (R n) z.1 hs] using hb
    · simp only [leftHalf, indicator_of_notMem
        (show z ∉ {z : ℝ × ℝ | z.1 + -R n < 0} from hs), norm_zero]
      positivity
  have hright_lim (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      Tendsto (fun n ↦ rightHalf (R n) (f n) z) atTop (𝓝 0) := by
    apply (tendsto_congr' ?_).2 (hplus z hz)
    filter_upwards [hR.eventually (eventually_ge_atTop (-z.1))] with n hn
    have hs : 0 ≤ z.1 + R n := by linarith
    simp only [rightHalf, indicator_of_mem
      (show z ∈ {z : ℝ × ℝ | 0 ≤ z.1 + R n} from hs)]
  have hleft_lim (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      Tendsto (fun n ↦ leftHalf (R n) (f n) z) atTop (𝓝 0) := by
    apply (tendsto_congr' ?_).2 (hminus z hz)
    filter_upwards [hR.eventually (eventually_gt_atTop z.1)] with n hn
    have hs : z.1 + -R n < 0 := by linarith
    simp only [leftHalf, indicator_of_mem
      (show z ∈ {z : ℝ × ℝ | z.1 + -R n < 0} from hs)]
  let gplus : ℕ → ℝ × ℝ → V :=
    fun n z ↦ Real.exp (δ * |z.1|) • rightHalf (R n) (f n) z
  let gminus : ℕ → ℝ × ℝ → V :=
    fun n z ↦ Real.exp (δ * |z.1|) • leftHalf (R n) (f n) z
  have htplus : Tendsto (fun n ↦ eLpNorm (gplus n) p (volume.restrict openStrip))
      atTop (𝓝 0) :=
    tendsto_eLpNorm_exp_weight_of_exp_bound hp hδκ C _
      (fun n ↦ rightHalf_meas _ (hmeas n)) hright_bound hright_lim
  have htminus : Tendsto (fun n ↦ eLpNorm (gminus n) p (volume.restrict openStrip))
      atTop (𝓝 0) :=
    tendsto_eLpNorm_exp_weight_of_exp_bound hp hδκ C _
      (fun n ↦ leftHalf_meas _ (hmeas n)) hleft_bound hleft_lim
  have hw : Continuous (fun z : ℝ × ℝ ↦ Real.exp (δ * |z.1|)) := by fun_prop
  have hpmeas (n : ℕ) : AEStronglyMeasurable (gplus n) (volume.restrict openStrip) :=
    hw.aestronglyMeasurable.smul (rightHalf_meas _ (hmeas n))
  have hmmeas (n : ℕ) : AEStronglyMeasurable (gminus n) (volume.restrict openStrip) :=
    hw.aestronglyMeasurable.smul (leftHalf_meas _ (hmeas n))
  have heq (n : ℕ) :
      (fun z ↦ Real.exp (δ * BlockG2.sourceNeckExponent (R n) z.1) • f n z) =
        (fun z ↦ gplus n (z + (-R n, 0))) +
          (fun z ↦ gminus n (z + (R n, 0))) := by
    funext z
    by_cases hz : 0 ≤ z.1
    · simp [gplus, gminus, rightHalf, leftHalf, BlockG2.sourceNeckExponent,
        Prod.add_def, abs_of_nonneg hz, hz, not_lt.mpr hz, add_assoc, sub_eq_add_neg]
    · have hneg : z.1 < 0 := lt_of_not_ge hz
      have hexp : BlockG2.sourceNeckExponent (R n) z.1 = |z.1 + R n| := by
        rw [BlockG2.sourceNeckExponent, abs_of_neg hneg,
          show -z.1 - R n = -(z.1 + R n) by ring, abs_neg]
      simp [gplus, gminus, rightHalf, leftHalf, hexp, Prod.add_def,
        hz, hneg, add_assoc]
  have hnorm (n : ℕ) :
      eLpNorm (fun z ↦ Real.exp (δ * BlockG2.sourceNeckExponent (R n) z.1) • f n z)
          p (volume.restrict openStrip) ≤
        eLpNorm (gplus n) p (volume.restrict openStrip) +
          eLpNorm (gminus n) p (volume.restrict openStrip) := by
    rw [heq n]
    exact (eLpNorm_add_le hpone).trans_eq (by
      change eLpNorm (gplus n ∘ fun z ↦ z + (-R n, 0)) p
        (volume.restrict openStrip) +
          eLpNorm (gminus n ∘ fun z ↦ z + (R n, 0)) p
            (volume.restrict openStrip) = _
      rw [eLpNorm_comp_measurePreserving (hpmeas n)
        (measurePreserving_add_openStrip (-R n)),
        eLpNorm_comp_measurePreserving (hmmeas n)
          (measurePreserving_add_openStrip (R n))])
  have hupper : Tendsto (fun n ↦
      eLpNorm (gplus n) p (volume.restrict openStrip) +
        eLpNorm (gminus n) p (volume.restrict openStrip)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [add_zero] using htplus.add htminus
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
    (Eventually.of_forall hnorm)

/-- The rounded source weight has the same recovery conclusion, with the actual
neck-independent comparison factor `exp (2δ)`. -/
theorem tendsto_eLpNorm_movingNeckWeight_of_thick_convergence
    {p : ℝ≥0∞} (hp : p ≠ ⊤) (hpone : 1 ≤ p) {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hδκ : δ < κ) (C : ℝ≥0) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (f : ℕ → ℝ × ℝ → V)
    (hmeas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict openStrip))
    (hbound : ∀ n z, z ∈ openStrip →
      ‖f n z‖ ≤ C * Real.exp (-(κ * BlockG2.sourceNeckExponent (R n) z.1)))
    (hplus : ∀ z ∈ openStrip,
      Tendsto (fun n ↦ f n (z + (R n, 0))) atTop (𝓝 0))
    (hminus : ∀ z ∈ openStrip,
      Tendsto (fun n ↦ f n (z + (-R n, 0))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm
      (fun z ↦ Real.exp (δ * BlockG2.movingNeckExponent (R n) z.1) • f n z)
      p (volume.restrict openStrip)) atTop (𝓝 0) := by
  have ht := tendsto_eLpNorm_sourceNeckWeight_of_thick_convergence hp hpone hδκ C R hR
    f hmeas hbound hplus hminus
  have hnorm (n : ℕ) :
      eLpNorm (fun z ↦ Real.exp (δ * BlockG2.movingNeckExponent (R n) z.1) • f n z)
          p (volume.restrict openStrip) ≤ ENNReal.ofReal (Real.exp (2 * δ)) *
        eLpNorm (fun z ↦ Real.exp (δ * BlockG2.sourceNeckExponent (R n) z.1) • f n z)
          p (volume.restrict openStrip) := by
    have hw : Continuous
        (fun z : ℝ × ℝ ↦ Real.exp (δ * BlockG2.movingNeckExponent (R n) z.1)) := by
      unfold BlockG2.movingNeckExponent BlockG2.neckRadius
      fun_prop
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hw.aestronglyMeasurable.smul (hmeas n)) _ p
    exact Eventually.of_forall fun z ↦ by
      change ‖Real.exp (δ * BlockG2.movingNeckExponent (R n) z.1) • f n z‖ ≤
        Real.exp (2 * δ) *
          ‖Real.exp (δ * BlockG2.sourceNeckExponent (R n) z.1) • f n z‖
      simp only [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (BlockG2.movingNeckWeight_le δ (R n) z.1 hδ) (norm_nonneg (f n z))
  have hupper : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (2 * δ)) *
      eLpNorm (fun z ↦ Real.exp (δ * BlockG2.sourceNeckExponent (R n) z.1) • f n z)
        p (volume.restrict openStrip)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (a := ENNReal.ofReal (Real.exp (2 * δ))) ht (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
    (Eventually.of_forall hnorm)

/-- The recovery criterion for the actual three-slot raw block jet, with its
within-boundary derivatives and the rounded moving source weight. The unweighted
jet envelope and its translated thick limits remain the explicit geometric inputs. -/
theorem tendsto_eLpNorm_movingNeckJet_of_thick_convergence
    {p : ℝ≥0∞} (hp : p ≠ ⊤) (hpone : 1 ≤ p) {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hδκ : δ < κ) (C : ℝ≥0) (R : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (ξ : ℕ → ℝ × ℝ → Slice.Block.CornerCoordinates)
    (hmeas : ∀ n, AEStronglyMeasurable (NativeInterface.V2.stripJet 0 (ξ n))
      (volume.restrict openStrip))
    (hbound : ∀ n z, z ∈ openStrip →
      ‖NativeInterface.V2.stripJet 0 (ξ n) z‖ ≤
        C * Real.exp (-(κ * BlockG2.sourceNeckExponent (R n) z.1)))
    (hplus : ∀ z ∈ openStrip,
      Tendsto (fun n ↦ NativeInterface.V2.stripJet 0 (ξ n) (z + (R n, 0)))
        atTop (𝓝 0))
    (hminus : ∀ z ∈ openStrip,
      Tendsto (fun n ↦ NativeInterface.V2.stripJet 0 (ξ n) (z + (-R n, 0)))
        atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (BlockG2.movingNeckJet δ (R n) (ξ n)) p
      (volume.restrict openStrip)) atTop (𝓝 0) := by
  have ht := tendsto_eLpNorm_movingNeckWeight_of_thick_convergence hp hpone hδ hδκ C R hR
    (fun n ↦ NativeInterface.V2.stripJet 0 (ξ n)) hmeas hbound hplus hminus
  unfold BlockG2.movingNeckJet
  simpa only [NativeInterface.V2.stripJet, zero_mul, Real.exp_zero, one_smul] using ht

end JainFirst.Native.BlockG3

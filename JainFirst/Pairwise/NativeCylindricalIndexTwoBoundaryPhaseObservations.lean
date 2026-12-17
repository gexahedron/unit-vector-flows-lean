module

public import Mathlib.MeasureTheory.Function.Holder
public import JainFirst.Unconditional.Gluing.StripTranslationContinuity
public import JainFirst.Native.StripAnalysis.StripThreePieceFibreMaps

/-! Compact physical phase tests on weighted strips. This uses the
strip translation and Hölder pairing directly, without depending on the
particular trine parameter-family construction. The weighted reader
and norm estimate use the generic parts of the existing physical-phase
tests, with no change to the coordinate, support, or rescaling. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseObservations

open Floer NativeInterface.V2 Native.StripAnalysis JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "qDual" => ENNReal.ofReal (4 / 3)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ qDual) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
local instance : (qDual).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  norm_num

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A fixed compact interior smooth covector in the original fibre
trivialization, presented as a fixed covector multiplied by a smooth bump. -/
structure InteriorPhaseTest (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  cutoff : Point → ℝ
  smooth : ContDiff ℝ ∞ cutoff
  compact : HasCompactSupport cutoff
  interior : tsupport cutoff ⊆ openStrip
  covector : E →L[ℝ] ℝ

local notation "Raw" => Lp (E × E × E) 4 ν

def scalarUnweightField (δ : ℝ) (z : Point) : ℝ →L[ℝ] ℝ :=
  Real.exp (-δ * |z.1|) • ContinuousLinearMap.id ℝ ℝ

theorem memLp_scalarUnweightField (δ : ℝ) (hδ : 0 ≤ δ) :
    MemLp (scalarUnweightField δ) ∞ ν := by
  have hc : Continuous (scalarUnweightField δ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).smul continuous_const
  refine memLp_top_of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  rw [scalarUnweightField, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le).trans ?_
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (abs_nonneg _))

def scalarUnweightCoefficient (δ : ℝ) (hδ : 0 ≤ δ) : Lp (ℝ →L[ℝ] ℝ) ∞ ν :=
  (memLp_scalarUnweightField δ hδ).toLp (scalarUnweightField δ)

/-- The first coordinate of the weighted jet, paired with a fixed model
covector and divided by exactly the growing weight. -/
def scalarRawRead (δ : ℝ) (hδ : 0 ≤ δ) (ℓ : E →L[ℝ] ℝ) : Raw →L[ℝ] Lp ℝ 4 ν :=
  (Lp.operatorMultiplication 4 (scalarUnweightCoefficient δ hδ)).comp
    ((ℓ.comp (ContinuousLinearMap.fst ℝ E (E × E))).compLpL 4 ν)

theorem scalarRawRead_ae (δ : ℝ) (hδ : 0 ≤ δ) (ℓ : E →L[ℝ] ℝ) (v : Raw) :
    scalarRawRead δ hδ ℓ v =ᵐ[ν]
      fun z ↦ Real.exp (-δ * |z.1|) * ℓ ((v z).1) := by
  let L := ℓ.comp (ContinuousLinearMap.fst ℝ E (E × E))
  let y := L.compLpL 4 ν v
  have hc := (memLp_scalarUnweightField δ hδ).coeFn_toLp
  filter_upwards [Lp.operatorMultiplication_ae (scalarUnweightCoefficient δ hδ) y,
    L.coeFn_compLpL v, hc] with z hmul hread hfield
  change (Lp.operatorMultiplication 4 (scalarUnweightCoefficient δ hδ) y) z = _
  rw [hmul]
  change ((memLp_scalarUnweightField δ hδ).toLp (scalarUnweightField δ)) z (y z) = _
  rw [hfield]
  have hy : y z = ℓ ((v z).1) := hread
  rw [hy]
  rfl

namespace InteriorPhaseTest

variable (K : InteriorPhaseTest E)

theorem cutoff_memLp : MemLp K.cutoff qDual ν :=
  K.smooth.continuous.memLp_of_hasCompactSupport K.compact

def shiftedTest (a : ℝ) : Lp ℝ qDual ν :=
  nativeStripTranslateLp qDual a (K.cutoff_memLp.toLp K.cutoff)

private theorem shiftedTest_ae (a : ℝ) :
    K.shiftedTest a =ᵐ[ν] fun z ↦ K.cutoff (z + (a, 0)) :=
  (nativeStripTranslateLp_ae qDual a _).trans
    ((measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp
      K.cutoff_memLp.coeFn_toLp)

/-- On the fixed full jet space, the shifted test covector reads the
first, unweighted physical model coordinate; no trace-domain projection
or choice of one tube is involved. -/
def ambientFunctional (δ : ℝ) (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃L[ℝ] E) : Raw →L[ℝ] ℝ :=
  (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing ν qDual 4)
      (K.shiftedTest a)).comp (scalarRawRead δ hδ (K.covector.comp e.toContinuousLinearMap))

theorem ambientFunctional_apply (δ : ℝ) (hδ : 0 ≤ δ) (a : ℝ) (e : E ≃L[ℝ] E) (x : Raw) :
    K.ambientFunctional δ hδ a e x =
      ∫ z, K.cutoff (z + (a, 0)) *
        (Real.exp (-δ * |z.1|) * K.covector (e ((x z).1))) ∂ν := by
  unfold ambientFunctional
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [K.shiftedTest_ae a,
    scalarRawRead_ae δ hδ (K.covector.comp e.toContinuousLinearMap) x] with z htest hread
  rw [htest, hread]
  rfl

/-- Dual norm continuity at every neck comes from strong translation of
the test, not of all possible primal states in the source unit ball. -/
theorem continuous_ambientFunctional (δ : ℝ) (hδ : 0 ≤ δ) (e : E ≃L[ℝ] E) :
    Continuous (fun a ↦ K.ambientFunctional δ hδ a e) := by
  have hShift : Continuous K.shiftedTest :=
    continuous_nativeStripTranslateLp (by simp : qDual ≠ ⊤) _
  let pair : Lp ℝ qDual ν →L[ℝ] (Lp ℝ 4 ν →L[ℝ] ℝ) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing ν qDual 4
  let read : Raw →L[ℝ] Lp ℝ 4 ν :=
    scalarRawRead δ hδ (K.covector.comp e.toContinuousLinearMap)
  have hc : Continuous (fun _ : ℝ ↦ read) := continuous_const
  have hp : Continuous (fun a : ℝ ↦ pair (K.shiftedTest a)) := pair.continuous.comp hShift
  exact hp.clm_comp hc

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The actual weighted source covector. It restricts the raw reader to
the literal (neck-dependent) nonlinear splice trace planes. -/
def sourceFunctional (K : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (a : ℝ) (e : E ≃L[ℝ] E) :
    StripW1p δ planes 4 →L[ℝ] ℝ :=
  (K.ambientFunctional δ hδ a e).comp (StripW1p δ planes 4).subtypeL

/-- Rescaling by the neck weight, with the original compact cutoff
unchanged. This is the test density on the weighted raw value. -/
def neckScaledTestFunction (δ a : ℝ) (z : Point) : ℝ :=
  K.cutoff (z + (a, 0)) * Real.exp (δ * (|a| - |z.1|))

theorem neckScaledTest_memLp (δ a : ℝ) : MemLp (K.neckScaledTestFunction δ a) qDual ν := by
  have hc : Continuous (K.neckScaledTestFunction δ a) :=
    (K.smooth.continuous.comp (continuous_id.add continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_fst.abs)))
  have hs : HasCompactSupport (fun z : Point ↦ K.cutoff (z + (a, 0))) :=
    K.compact.comp_homeomorph (Homeomorph.addRight ((a, 0) : Point))
  exact hc.memLp_of_hasCompactSupport hs.mul_right

def neckScaledTest (δ a : ℝ) : Lp ℝ qDual ν :=
  (K.neckScaledTest_memLp δ a).toLp (K.neckScaledTestFunction δ a)

private theorem shiftedTest_ae_for_bound (a : ℝ) :
    K.shiftedTest a =ᵐ[ν] fun z ↦ K.cutoff (z + (a, 0)) :=
  (nativeStripTranslateLp_ae qDual a _).trans
    ((measurePreserving_nativeStripShift a).quasiMeasurePreserving.ae_eq_comp
      K.cutoff_memLp.coeFn_toLp)

/-- All of the cutoff support shifts with the same neck. The triangle
inequality bounds the exponent on that support, uniformly in the shift
and without any use of an unknown smooth phase extension. -/
theorem norm_neckScaledTest_le (δ : ℝ) (hδ : 0 ≤ δ) (a R : ℝ)
    (hR : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R) :
    ‖K.neckScaledTest δ a‖ ≤
      Real.exp (δ * R) * ‖K.cutoff_memLp.toLp K.cutoff‖ := by
  have hShift : ‖K.shiftedTest a‖ = ‖K.cutoff_memLp.toLp K.cutoff‖ :=
    (nativeStripTranslateLp qDual a).norm_map _
  rw [← hShift]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(K.neckScaledTest_memLp δ a).coeFn_toLp, K.shiftedTest_ae_for_bound a]
    with z hz hCut
  have hz' : K.neckScaledTest δ a z = K.neckScaledTestFunction δ a z := hz
  rw [hz', hCut, neckScaledTestFunction]
  by_cases h : K.cutoff (z + (a, 0)) = 0
  · simp [h]
  · have hSupport : |z.1 + a| ≤ R := hR _ (subset_tsupport _ h)
    have hTri : |a| ≤ |z.1 + a| + |z.1| := by
      calc
        |a| = |(z.1 + a) - z.1| := by rw [add_sub_cancel_left]
        _ ≤ _ := abs_sub _ _
    have hExp : Real.exp (δ * (|a| - |z.1|)) ≤ Real.exp (δ * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hSupport, hTri]) hδ)
    rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _), mul_comm ‖K.cutoff _‖]
    exact mul_le_mul_of_nonneg_right hExp (norm_nonneg _)

/-- The literal original weighted covector times the longitudinal
exponential is exactly pairing with the bounded rescaled test. -/
theorem neckScaled_ambient_eq_pairing (δ : ℝ) (hδ : 0 ≤ δ) (a : ℝ)
    (e : E ≃L[ℝ] E) :
    Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e =
      (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing ν qDual 4)
        (K.neckScaledTest δ a)).comp
        (((K.covector.comp e.toContinuousLinearMap).comp
          (ContinuousLinearMap.fst ℝ E (E × E))).compLpL 4 ν) := by
  let L := (K.covector.comp e.toContinuousLinearMap).comp
    (ContinuousLinearMap.fst ℝ E (E × E))
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply, smul_eq_mul, K.ambientFunctional_apply,
    ← integral_const_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(K.neckScaledTest_memLp δ a).coeFn_toLp, L.coeFn_compLpL x] with z hz hl
  have hz' : K.neckScaledTest δ a z = K.neckScaledTestFunction δ a z := hz
  change Real.exp (δ * |a|) *
      (K.cutoff (z + (a, 0)) * (Real.exp (-δ * |z.1|) * K.covector (e ((x z).1)))) =
    K.neckScaledTest δ a z * ((L.compLpL 4 ν x) z)
  rw [hz', hl, neckScaledTestFunction]
  change _ = (K.cutoff (z + (a, 0)) * Real.exp (δ * (|a| - |z.1|))) *
    K.covector (e ((x z).1))
  rw [show δ * (|a| - |z.1|) = δ * |a| + -δ * |z.1| by ring, Real.exp_add]
  ring

/-- Uniform in *all* shifts at the fixed weight. Equivalently the
unscaled dual norm is bounded by a fixed constant times exp(-δ |a|). -/
theorem exists_uniform_neckScaled_ambient_bound (δ : ℝ) (hδ : 0 ≤ δ)
    (e : E ≃L[ℝ] E) :
    ∃ B > (0 : ℝ), ∀ a : ℝ, ‖Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e‖ ≤ B := by
  obtain ⟨R, hR⟩ := K.compact.isCompact.isBounded.subset_closedBall (0 : Point)
  have hR₁ : ∀ w ∈ tsupport K.cutoff, |w.1| ≤ R := by
    intro w hw
    have hh := hR hw
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hh
    exact (le_max_left _ _).trans hh
  let pair : Lp ℝ qDual ν →L[ℝ] (Lp ℝ 4 ν →L[ℝ] ℝ) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).lpPairing ν qDual 4
  let read : Raw →L[ℝ] Lp ℝ 4 ν :=
    ((K.covector.comp e.toContinuousLinearMap).comp
      (ContinuousLinearMap.fst ℝ E (E × E))).compLpL 4 ν
  let C := (‖pair‖ * (Real.exp (δ * R) * ‖K.cutoff_memLp.toLp K.cutoff‖)) * ‖read‖
  refine ⟨C + 1, by dsimp [C]; positivity, fun a ↦ ?_⟩
  rw [K.neckScaled_ambient_eq_pairing]
  change ‖(pair (K.neckScaledTest δ a)).comp read‖ ≤ C + 1
  calc
    _ ≤ ‖pair (K.neckScaledTest δ a)‖ * ‖read‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ C := mul_le_mul_of_nonneg_right
      ((pair.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (K.norm_neckScaledTest_le δ hδ a R hR₁) (norm_nonneg _))) (norm_nonneg _)
    _ ≤ _ := le_add_of_nonneg_right (by norm_num)

/-- The bound descends to every literal moving trace domain without
projecting the source or altering its weight. -/
theorem exists_uniform_neckScaled_source_bound (δ : ℝ) (hδ : 0 ≤ δ)
    (e : E ≃L[ℝ] E) : ∃ B > (0 : ℝ), ∀ (a : ℝ)
      (planes : Bool → ℝ → Submodule ℝ E),
      ‖Real.exp (δ * |a|) •
        (K.sourceFunctional hδ a e : StripW1p δ planes 4 →L[ℝ] ℝ)‖ ≤ B := by
  obtain ⟨B,hB,hBounds⟩ := K.exists_uniform_neckScaled_ambient_bound δ hδ e
  refine ⟨B,hB, fun a planes ↦ ContinuousLinearMap.opNorm_le_bound _ hB.le (fun x ↦ ?_)⟩
  change ‖(Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e) x.val‖ ≤ B * ‖x‖
  exact ((Real.exp (δ * |a|) • K.ambientFunctional δ hδ a e).le_opNorm x.val).trans
    (mul_le_mul_of_nonneg_right (hBounds a) (norm_nonneg _))

end InteriorPhaseTest

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseObservations

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseObservations.InteriorPhaseTest.ambientFunctional_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseObservations.InteriorPhaseTest.ambientFunctional_apply

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseObservations.InteriorPhaseTest.continuous_ambientFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseObservations.InteriorPhaseTest.continuous_ambientFunctional

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseObservations.InteriorPhaseTest.exists_uniform_neckScaled_source_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseObservations.InteriorPhaseTest.exists_uniform_neckScaled_source_bound

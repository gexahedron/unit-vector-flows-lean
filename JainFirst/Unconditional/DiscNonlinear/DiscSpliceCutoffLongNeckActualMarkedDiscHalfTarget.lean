module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedFixedScaleCompletion
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckMarkedLogAnnulusDensity
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeTest
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! On the disc-facing half of the retained logarithmic middle window the
fourth-power target mass in polar coordinates is exactly the restricted mass
in the actual marked target. Use an arbitrary representative of the original
completed derivative, not pointwise values of an equivalence class.
No smoothness of that representative or frame bound is required. -/

@[expose] public noncomputable section
open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ENNReal ContDiff Manifold
namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue TrineFace
open JainFirst.StripGluing JainFirst.StripGluing.Nonlinear
set_option autoImplicit false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval

private theorem targetFourth {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} (b : Lp F 4 μ) :
    (∫ z, ‖b z‖ ^ (4 : ℕ) ∂μ) = ‖b‖ ^ (4 : ℕ) := by
  have hb : Integrable (fun z ↦ ‖b z‖ ^ (4 : ℕ)) μ :=
    (Lp.memLp b).integrable_norm_pow (p := 4) (by norm_num)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦
    pow_nonneg (norm_nonneg (b z)) 4) hb.aestronglyMeasurable]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (4 : NNReal)) (by norm_num)
    (Lp.aestronglyMeasurable b)
  have he : eLpNorm b 4 μ ^ (4 : ℕ) = ∫⁻ z, ‖b z‖ₑ ^ (4 : ℕ) ∂μ := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_ofNat] using h
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← he, ENNReal.toReal_pow, Lp.norm_def]

/-- Test the disc half `x=R*(t-1/2)≤0` of the original polar rectangle against
the *old* derivative and bound its fourth mass by the norm of the very same
derivative in the *marked* target, at constant one. In particular `f` may be
the canonical representative with the reflexive a.e. law, or a genuine smooth
core readback already proved a.e. in the original conformal measure. -/
theorem discNeck_actualMarkedDerivative_discHalf_fourth
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
    {c : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M}
    {centre : C(Sq,M)} {δ : ℝ} {side : Bool} {node R : ℝ}
    (hR : 0 < R) (hHead : Real.exp (-R) < 1 / 8)
    (Q : ConformalRetainedDiscSection A c lower upper centre δ side node (Real.exp (-3*R)))
    (v : FaceConformalW1p side node (Real.exp (-3*R)) δ Q.native.chart.planes)
    (f : Point → E) (hf : f =ᵐ[faceConformalMeasure side node (Real.exp (-3*R))]
      (Q.derivative v : Point → E)) :
    let ε := Real.exp (-3*R)
    let p := discNeckLogPolar side node R
    let B : Set Point := {z | discNeckPhysicalClock side node R z ≤ 1/2}
    let Aminus := discNeckPhysicalWindow side node R ∩ B
    let Y := markedInsertionTargetEquiv (E := E) side node Q.scale_pos (Q.derivative v)
    let mass := ∫ q in discNeckLogRectangle, (R * markedLogAnnulusDensity side node R q) *
      (if q.1 ≤ 1/2 then ‖f (p q)‖ ^ (4 : ℕ) else 0)
    mass = (∫ z in Aminus, ‖Y z‖ ^ (4 : ℕ) ∂markedInsertionMeasure side node ε) ∧
      mass ≤ ‖Y‖ ^ (4 : ℕ) := by
  classical
  let ε := Real.exp (-3*R)
  let μ := faceConformalMeasure side node ε
  let μ' := markedInsertionMeasure side node ε
  let p := discNeckLogPolar side node R
  let N := discNeckPhysicalWindow side node R
  let B : Set Point := {z | discNeckPhysicalClock side node R z ≤ 1/2}
  let Aminus := N ∩ B
  let Y := markedInsertionTargetEquiv (E := E) side node Q.scale_pos (Q.derivative v)
  let W := markedInsertionWeight side node ε
  let w (z : Point) := markedPunctureNeckWeight ε (sideCoordinate side node z)
  let d (z : Point) := ENNReal.ofReal ((W z) ^ (4 : ℕ))
  let F (z : Point) := ‖f z‖ ^ (4 : ℕ)
  let mass := ∫ q in discNeckLogRectangle, (R * markedLogAnnulusDensity side node R q) *
    (if q.1 ≤ 1/2 then F (p q) else 0)
  have hN : MeasurableSet N := discNeckPhysicalWindow_measurable side node hR
  have hLog : Measurable (fun z : Point ↦ Real.log ‖sideCoordinate side node z‖) :=
    Real.measurable_log.comp (sideCoordinate_contDiff side node).continuous.measurable.norm
  have hClock : Measurable (discNeckPhysicalClock side node R) :=
    (Measurable.div_const hLog R).add_const 2
  have hB : MeasurableSet B := measurableSet_le hClock measurable_const
  have hA : MeasurableSet Aminus := hN.inter hB
  have hd : Measurable d :=
    ((markedInsertionWeight_continuous side node Q.scale_pos).measurable.pow_const 4).ennreal_ofReal
  have hdμ : μ' = μ.withDensity d := by
    change μ.withDensity (fun z ↦ ‖W z‖ₑ ^ (4 : ℝ≥0∞).toReal) = μ.withDensity d
    apply congrArg (Measure.withDensity μ)
    funext z
    have hw : 0 ≤ W z := (markedInsertionWeight_lower_pos Q.scale_pos).le.trans
      (markedInsertionWeight_bounds side node Q.scale_pos z).1
    change ‖W z‖ₑ ^ (4 : ℝ≥0∞).toReal = ENNReal.ofReal ((W z) ^ (4 : ℕ))
    rw [Real.eNorm_eq_ofReal hw, ENNReal.toReal_ofNat, ENNReal.rpow_ofNat,
      ENNReal.ofReal_pow hw]
  have hcore (z : Point) (hz : z ∈ N) : W z = w z := by
    change z ∈ p '' discNeckLogRectangle at hz
    obtain ⟨q,hq,rfl⟩ := hz
    apply markedInsertionWeight_eq_core
    rw [discNeckLogPolar_sideCoordinate_norm]
    exact (discNeckLogRadius_window hR (Ioo_subset_Icc_self hq.1)).2.trans hHead.le
  have hcoordinates (q : Point) (hq : q ∈ discNeckLogRectangle) :
      p q ∈ B ↔ q.1 ≤ 1/2 := by
    have he : discNeckPhysicalClock side node R (p q) = q.1 :=
      congrArg Prod.fst (discNeckLogPolar_inverseCoordinates side node hR hq)
    change discNeckPhysicalClock side node R (p q) ≤ 1/2 ↔ _
    rw [he]
  have hmass : mass = ∫ z in Aminus, F z ∂μ' := by
    calc
      mass = ∫ q in discNeckLogRectangle, (R * markedLogAnnulusDensity side node R q) *
          B.indicator F (p q) := by
        apply setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
        intro q hq
        change (R * markedLogAnnulusDensity side node R q) *
            (if q.1 ≤ 1/2 then F (p q) else 0) =
          (R * markedLogAnnulusDensity side node R q) * B.indicator F (p q)
        by_cases h : q.1 ≤ 1/2
        · rw [ite_eq_left h, Set.indicator_of_mem ((hcoordinates q hq).mpr h)]
        · rw [ite_eq_right h, Set.indicator_of_notMem (fun hz ↦ h ((hcoordinates q hq).mp hz))]
      _ = ∫ z in N, (w z)^4 * B.indicator F z ∂μ :=
        (integral_markedLogAnnulusDensity_original side node hR (B.indicator F)).symm
      _ = ∫ z in Aminus, (W z)^4 * F z ∂μ := by
        rw [show Aminus = N ∩ B from rfl, ← setIntegral_indicator hB]
        apply setIntegral_congr_fun hN
        intro z hz
        by_cases h : z ∈ B
        · simp only [Set.indicator_of_mem h, hcore z hz]
        · simp only [Set.indicator_of_notMem h, mul_zero]
      _ = ∫ z in Aminus, F z ∂μ' := by
        rw [hdμ, setIntegral_withDensity_eq_setIntegral_toReal_smul hd
          (Eventually.of_forall fun z ↦ ENNReal.ofReal_lt_top) F hA]
        apply setIntegral_congr_fun hA
        intro z _
        change (W z)^4 * F z = (ENNReal.ofReal ((W z)^4)).toReal * F z
        rw [ENNReal.toReal_ofReal (show 0 ≤ (W z)^4 by positivity)]
  have hAC : μ' ≪ μ := by rw [hdμ]; exact withDensity_absolutelyContinuous _ _
  have hY : f =ᵐ[μ'] (Y : Point → E) := (hf.filter_mono hAC.ae_le).trans
    (markedInsertionTargetEquiv_ae side node Q.scale_pos (Q.derivative v)).symm
  have hmassY : mass = ∫ z in Aminus, ‖Y z‖ ^ (4 : ℕ) ∂μ' := by
    rw [hmass]
    apply integral_congr_ae
    filter_upwards [hY.restrict (s := Aminus)] with z hz
    change ‖f z‖ ^ (4 : ℕ) = ‖Y z‖ ^ (4 : ℕ)
    rw [hz]
  change mass = _ ∧ mass ≤ _
  refine ⟨hmassY, hmassY.le.trans ?_⟩
  have hInt : Integrable (fun z ↦ ‖Y z‖ ^ (4 : ℕ)) μ' :=
    (Lp.memLp Y).integrable_norm_pow (p := 4) (by norm_num)
  exact (setIntegral_le_integral hInt (Eventually.of_forall fun z ↦ pow_nonneg
    (norm_nonneg (Y z)) 4)).trans_eq (targetFourth Y)

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeck_actualMarkedDerivative_discHalf_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeck_actualMarkedDerivative_discHalf_fourth

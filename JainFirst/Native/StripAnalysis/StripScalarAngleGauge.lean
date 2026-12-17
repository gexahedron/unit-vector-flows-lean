module

public import JainFirst.Native.StripAnalysis.StripScalarAngleFredholm
public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes
import all JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.StripAnalysis.FibreDefect
import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Exact scalar angle transport between the physical and unwound weighted strip domains. -/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (memLp_top_stripFibreJetField_of_bound stripOpen_ae
  stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (ℂ →L[ℝ] ℂ)
local notation "J" => scalarStripComplexStructure
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "mulC" => (ContinuousLinearMap.mul ℝ ℂ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

private def angleUnit (q : ℝ → ℝ) (z : Point) : ℂ := Complex.exp ((q z.1 * z.2 : ℝ) * I)

private def angleGauge (q : ℝ → ℝ) (z : Point) : Endomorphism := mulC (angleUnit q z)

private theorem angleGauge_apply (q : ℝ → ℝ) (z : Point) (v : ℂ) :
    angleGauge q z v = angleUnit q z * v := rfl

private theorem contDiff_angleGauge {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (angleGauge q) :=
  (ContinuousLinearMap.mul ℝ ℂ).contDiff.comp (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp ((hq.comp contDiff_fst).mul contDiff_snd)).mul contDiff_const))

private theorem norm_mulC_le (v : ℂ) : ‖mulC v‖ ≤ ‖v‖ :=
  (mulC v).opNorm_le_bound (norm_nonneg _) fun w ↦ by rw [ContinuousLinearMap.mul_apply', norm_mul]

private theorem norm_angleGauge_le (q : ℝ → ℝ) (z : Point) : ‖angleGauge q z‖ ≤ 1 :=
  (norm_mulC_le _).trans_eq (Complex.norm_exp_ofReal_mul_I _)

private theorem fderiv_angleGauge_partials {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (z : Point) :
    fderiv ℝ (angleGauge q) z (1, 0) = mulC (angleUnit q z * ((deriv q z.1 * z.2 : ℝ) * I)) ∧
    fderiv ℝ (angleGauge q) z (0, 1) = mulC (angleUnit q z * ((q z.1 : ℝ) * I)) := by
  have hq' := ((hq.differentiable (by simp) z.1).hasDerivAt.comp_hasFDerivAt z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hExp := ((Complex.ofRealCLM.hasFDerivAt.comp z hq').mul_const I).cexp
  have hd := ((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z hExp).fderiv
  change fderiv ℝ (angleGauge q) z = _ at hd
  rw [hd]
  constructor
  · simp only [ContinuousLinearMap.comp_apply]
    apply congrArg (ContinuousLinearMap.mul ℝ ℂ)
    simp [angleUnit, mul_comm, mul_left_comm]
  · simp only [ContinuousLinearMap.comp_apply]
    apply congrArg (ContinuousLinearMap.mul ℝ ℂ)
    simp [angleUnit, mul_comm, mul_assoc]

private theorem norm_gauge_s_le {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {z : Point}
    (hz : z ∈ Floer.openStrip) :
    ‖fderiv ℝ (angleGauge q) z (1, 0)‖ ≤ ‖deriv q z.1‖ := by
  have ht : |z.2| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], hz.2.le⟩
  rw [(fderiv_angleGauge_partials hq z).1]
  refine (norm_mulC_le _).trans ?_
  rw [norm_mul, norm_mul, show ‖angleUnit q z‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
    Complex.norm_I, Complex.norm_real, norm_mul, one_mul, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) ht

private theorem norm_gauge_t_le {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (z : Point) :
    ‖fderiv ℝ (angleGauge q) z (0, 1)‖ ≤ ‖q z.1‖ := by
  rw [(fderiv_angleGauge_partials hq z).2]
  refine (norm_mulC_le _).trans_eq ?_
  rw [norm_mul, norm_mul, show ‖angleUnit q z‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
    Complex.norm_I, Complex.norm_real, one_mul, mul_one]

private theorem memLp_angleGauge (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) :
    MemLp (angleGauge q) ∞ ν :=
  memLp_top_of_bound (contDiff_angleGauge hq).continuous.aestronglyMeasurable 1
    (ae_of_all _ (norm_angleGauge_le q))

private theorem memLp_angleGauge_jet (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ))
    (B : ℝ) (hB : ∀ s, ‖deriv q s‖ ≤ B) :
    MemLp (JainFirst.Native.Slice.Block.stripFibreJetField (angleGauge q)) ∞ ν := by
  refine memLp_top_stripFibreJetField_of_bound _ ((contDiff_angleGauge hq).of_le (by simp)).contDiffOn
    (1 + (B + ‖q‖)) ?_
  intro z hz
  have hD := norm_plane_linearMap_le_directions (fderiv ℝ (angleGauge q) z)
  change ‖fderiv ℝ (angleGauge q) z‖ ≤
    ‖fderiv ℝ (angleGauge q) z (1, 0)‖ + ‖fderiv ℝ (angleGauge q) z (0, 1)‖ at hD
  exact add_le_add (norm_angleGauge_le q z) (hD.trans (add_le_add
    ((norm_gauge_s_le hq hz).trans (hB z.1)) ((norm_gauge_t_le hq z).trans (q.norm_coe_le_norm _))))

private theorem angleGauge_zero (q : ℝ → ℝ) (s : ℝ) (v : ℂ) : angleGauge q (s, 0) v = v := by
  simp [angleGauge_apply, angleUnit]

private theorem angleUnit_mul_inv (q : ℝ → ℝ) (z : Point) :
    angleUnit (-q) z * angleUnit q z = 1 := by
  rw [angleUnit, angleUnit, ← Complex.exp_add]
  simp only [Pi.neg_apply, neg_mul, Complex.ofReal_neg]
  rw [neg_add_cancel, Complex.exp_zero]

private theorem angleGauge_inverse (q : ℝ → ℝ) (z : Point) (v : ℂ) :
    angleGauge (-q) z (angleGauge q z v) = v ∧ angleGauge q z (angleGauge (-q) z v) = v := by
  have h := angleUnit_mul_inv q z
  simp only [angleGauge_apply, ← mul_assoc, h, one_mul, show angleUnit q z * angleUnit (-q) z = 1 by
    rw [mul_comm, h], and_self]

private theorem scalarStripAngleVector_eq_angleUnit (q : ℝ → ℝ) (s : ℝ) :
    scalarStripAngleVector (q s) = angleUnit (-q) (s, 1) := by
  simp only [scalarStripAngleVector, angleUnit, Pi.neg_apply, mul_one]

private def forwardGauge (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ))
    (B : ℝ) (hB : ∀ s, ‖deriv q s‖ ≤ B) :
    StripFibreMap (scalarStripAngledPlanes q) scalarStripRealPlanes where
  toFun := angleGauge q
  smooth := (contDiff_angleGauge hq).contDiffOn
  jetBound := memLp_angleGauge_jet q hq B hB
  valueBound := memLp_angleGauge q hq
  mapsPlanes := by
    intro s
    constructor
    · intro v hv
      rwa [angleGauge_zero]
    · intro v hv
      change v ∈ scalarStripAngledPlanes q true s at hv
      rw [scalarStripAngledPlanes_true, Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [map_smul, scalarStripAngleVector_eq_angleUnit, angleGauge_apply]
      change c • (angleUnit q (s, 1) * angleUnit (-q) (s, 1)) ∈ scalarStripRealLine
      rw [mul_comm, angleUnit_mul_inv]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private def backwardGauge (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ))
    (B : ℝ) (hB : ∀ s, ‖deriv q s‖ ≤ B) :
    StripFibreMap scalarStripRealPlanes (scalarStripAngledPlanes q) where
  toFun := angleGauge (-q)
  smooth := (contDiff_angleGauge hq.neg).contDiffOn
  jetBound := memLp_angleGauge_jet (-q) hq.neg B (fun s ↦ by
    change ‖deriv (-(q : ℝ → ℝ)) s‖ ≤ B
    rw [deriv.neg, norm_neg]
    exact hB s)
  valueBound := memLp_angleGauge (-q) hq.neg
  mapsPlanes := by
    intro s
    constructor
    · intro v hv
      rwa [angleGauge_zero]
    · intro v hv
      change v ∈ scalarStripRealLine at hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [map_smul, angleGauge_apply, mul_one, ← scalarStripAngleVector_eq_angleUnit,
        scalarStripAngledPlanes_true]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private theorem angleGauge_CRCorrection_eq (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ))
    (z : Point) :
    stripFibreCRCorrection (angleGauge q) (fun _ ↦ J) 0 (scalarStripPotential q) z =
      fderiv ℝ (angleGauge q) z (1, 0) := by
  ext v
  simp only [stripFibreCRCorrection, Pi.zero_apply, ContinuousLinearMap.comp_zero, sub_zero,
    add_apply, ContinuousLinearMap.comp_apply, scalarStripPotential,
    smul_apply, ContinuousLinearMap.id_apply, angleGauge_apply,
    (fderiv_angleGauge_partials hq z).2, ContinuousLinearMap.mul_apply', Complex.real_smul]
  have hj (w : ℂ) : J w = I * w := AlmostComplexStructure.ofComplexModule_apply w
  rw [hj, show I * (angleUnit q z * ((q z.1 : ℂ) * I) * v) = -((q z.1 : ℂ) * (angleUnit q z * v)) by
    calc
      _ = (I * I) * ((q z.1 : ℂ) * (angleUnit q z * v)) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_one_mul]]
  abel

private theorem angle_deriv_tail {q : ℝ → ℝ} {s R l r : ℝ}
    (hl : ∀ t < -R, q t = l) (hr : ∀ t > R, q t = r) (hs : R < |s|) :
    deriv q s = 0 := by
  have h : s < -R ∨ R < s := by
    by_contra! h
    exact (not_le_of_gt hs) (abs_le.mpr h)
  rcases h with h | h
  · have he : q =ᶠ[𝓝 s] (fun _ ↦ l) := eventually_of_mem (Iio_mem_nhds h) fun t ht ↦ hl t ht
    rw [he.deriv_eq, deriv_const]
  · have he : q =ᶠ[𝓝 s] (fun _ ↦ r) := eventually_of_mem (Ioi_mem_nhds h) fun t ht ↦ hr t ht
    rw [he.deriv_eq, deriv_const]

private theorem exists_norm_angle_deriv_le {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) {R l r : ℝ}
    (hl : ∀ s < -R, q s = l) (hr : ∀ s > R, q s = r) :
    ∃ B ≥ (0 : ℝ), ∀ s, ‖deriv q s‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hq.continuous_deriv (by simp)).continuousOn (s := Icc (-R) R))
  refine ⟨max B 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases hs : |s| ≤ R
  · exact (hB s (abs_le.mp hs)).trans (le_max_left _ _)
  · rw [angle_deriv_tail hl hr (lt_of_not_ge hs), norm_zero]
    exact le_max_right _ _

/-- Unwinding the boundary induces an isomorphism of the two native weighted
domains. Its actual CR defect decays, so it identifies the physical index
with that of the flat-trace operator with scalar potential. -/
theorem fredholm_index_scalarStripAngled_eq_operator
    (q : ℝ →ᵇ ℝ) (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) {R left right δ : ℝ} (hδ : 0 ≤ δ)
    (hleft : ∀ s < -R, q s = left) (hright : ∀ s > R, q s = right)
    (hFred : (stripConstantPrincipal J δ (scalarStripAngledPlanes q) 4).IsFredholm) :
    (scalarStripOperator q δ 4).IsFredholm ∧
      (scalarStripOperator q δ 4).index =
        (stripConstantPrincipal J δ (scalarStripAngledPlanes q) 4).index := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_angle_deriv_le hq hleft hright
  let A := forwardGauge q hq B hB
  let C := backwardGauge q hq B hB
  let S := scalarStripPotential q
  have hS : MemLp (stripFibreCRCorrection A.toFun (fun _ ↦ J) 0 S) ∞ ν := by
    change MemLp (stripFibreCRCorrection (angleGauge q) (fun _ ↦ J) 0 (scalarStripPotential q)) ∞ ν
    rw [funext (angleGauge_CRCorrection_eq q hq)]
    apply memLp_top_of_bound (((contDiff_angleGauge hq).continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable B
    filter_upwards [stripOpen_ae] with z hz
    exact (norm_gauge_s_le hq hz).trans (hB z.1)
  have hD : ∀ᵐ z ∂ν, ‖stripFibreCRCorrection A.toFun (fun _ ↦ J) 0 S z‖ ≤
      (B * Real.exp R) * Real.exp (-1 * |z.1|) := by
    filter_upwards [stripOpen_ae] with z hz
    change ‖stripFibreCRCorrection (angleGauge q) (fun _ ↦ J) 0 (scalarStripPotential q) z‖ ≤ _
    rw [angleGauge_CRCorrection_eq q hq z]
    refine (norm_gauge_s_le hq hz).trans ?_
    by_cases hs : |z.1| ≤ R
    · calc
        _ ≤ B := hB z.1
        _ ≤ (B * Real.exp R) * Real.exp (-1 * |z.1|) := by
          rw [mul_assoc, ← Real.exp_add]
          exact le_mul_of_one_le_right hB0 (Real.one_le_exp_iff.mpr (by linarith))
    · rw [angle_deriv_tail hleft hright (lt_of_not_ge hs), norm_zero]
      positivity
  have hA : ∀ᵐ z ∂ν, ∀ v, C.toFun z (A.toFun z v) = v :=
    ae_of_all _ fun z v ↦ (angleGauge_inverse q z v).1
  have hC : ∀ᵐ z ∂ν, ∀ v, A.toFun z (C.toFun z v) = v :=
    ae_of_all _ fun z v ↦ (angleGauge_inverse q z v).2
  have hJ : ∀ᵐ z ∂ν, ∀ v, J (A.toFun z v) = A.toFun z (J v) := by
    apply ae_of_all
    intro z v
    change J (angleGauge q z v) = angleGauge q z (J v)
    have hj (w : ℂ) : J w = I * w := AlmostComplexStructure.ofComplexModule_apply w
    rw [hj, angleGauge_apply, angleGauge_apply, hj]
    ring
  have hM : ∀ᵐ z ∂ν, ∀ u : ℂ × ℂ × ℂ,
      scalarStripPrincipalSymbol z u = u.2.1 + J u.2.2 + (0 : Point → Endomorphism) z u.1 := by
    simpa only [Pi.zero_apply, zero_apply, add_zero] using scalarStripPrincipalSymbol_ae
  have hM' : ∀ᵐ z ∂ν, ∀ u : ℂ × ℂ × ℂ,
      (exists_scalarStripCoefficient q).choose z u = u.2.1 + J u.2.2 + S z u.1 :=
    (exists_scalarStripCoefficient q).choose_spec
  rw [stripConstantPrincipal_scalar_eq_jetOperator] at hFred ⊢
  exact fredholm_index_stripJetOperator_of_fibreGauge δ hδ (scalarStripAngledPlanes q)
    scalarStripRealPlanes (p := (4 : ℝ≥0)) (by norm_num) A C hA hC (fun _ ↦ J) (fun _ ↦ J)
    0 S scalarStripPrincipalSymbol (exists_scalarStripCoefficient q).choose hM hM' hJ hS
    (by positivity) (by norm_num) hD hFred

end JainFirst.Native.StripAnalysis


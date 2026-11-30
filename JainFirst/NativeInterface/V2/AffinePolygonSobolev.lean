module

public import JainFirst.NativeInterface.Sobolev
public import JainFirst.NativeInterface.V2.AffineCylindricalSourceFrame
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.Polygon
import all JainFirst.NativeInterface.V2.AffineEndDifferential
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.Sobolev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual weighted norm data in the original disc and its selected affine ends. -/

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

private def endLength (i : Fin (n+1)) (w : ℂ) : ℝ :=
  (if i = 0 then 1 else -1) *
    (Real.log (normSq (w - (R.center i : ℂ)) / R.radius i ^ 2) / (2 * Real.pi))

/-- The smooth positive weight in the original closed punctured disc. -/
def cylindricalWeight (δ : ℝ) (z : ℂ) : ℝ :=
  let w := outputHalfPlaneCoordinate d z
  Real.exp (δ * ∑ i : Fin (n+1), R.collarCutoff i w * R.endLength i w)

private theorem endLength_contDiffAt (i : Fin (n+1)) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (fun z ↦ R.endLength i (outputHalfPlaneCoordinate d z)) z := by
  have hW := outputHalfPlaneCoordinate_contDiffAt d hz
  have hSq : 0 < normSq (outputHalfPlaneCoordinate d z - (R.center i : ℂ)) := by
    rw [normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr (R.endDisplacement_ne_zero i hz)) _
  have hPositive : 0 < normSq (outputHalfPlaneCoordinate d z - (R.center i : ℂ)) / R.radius i ^ 2 :=
    div_pos hSq (pow_pos (R.radius_pos i) _)
  have hNorm : ContDiffAt ℝ ∞ (fun x : ℂ ↦
      normSq (outputHalfPlaneCoordinate d x - (R.center i : ℂ)) / R.radius i ^ 2) z :=
    (contDiff_complexNormSq.contDiffAt.comp z
      (hW.sub (contDiffAt_const (c := (R.center i : ℂ))))).div_const _
  unfold endLength
  exact contDiffAt_const.mul ((hNorm.log hPositive.ne').div_const _)

theorem cylindricalWeight_contDiffAt (δ : ℝ) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (R.cylindricalWeight δ) z := by
  have hW := outputHalfPlaneCoordinate_contDiffAt d hz
  unfold cylindricalWeight
  apply ContDiffAt.exp
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro i _
  exact ((R.collarCutoff_contDiff i).contDiffAt.comp z hW).mul (R.endLength_contDiffAt i hz)

private theorem endLength_on_chart (i : Fin (n+1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    R.endLength i (outputHalfPlaneCoordinate d ((R.chart i).toFun p)) = |p.1| := by
  have hRad := R.strip_displacement i hp.2
  rw [← R.chart_apply i hp.2] at hRad
  have hLog :
      Real.log (normSq (outputHalfPlaneCoordinate d ((R.chart i).toFun p) - (R.center i : ℂ)) /
      R.radius i ^ 2) = -2 * Real.pi * p.1 := by
    rw [normSq_eq_norm_sq,hRad,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ (R.radius_pos i).ne'),
      pow_two,← Real.exp_add,Real.log_exp]
    ring
  unfold endLength
  rw [hLog]
  by_cases hi : i = 0
  · have hp' : p.1 ≤ 0 := by simpa [hi] using hp.1
    rw [ite_eq_left hi,abs_of_nonpos hp']
    field_simp [Real.pi_ne_zero]
  · have hp' : 0 ≤ p.1 := by simpa [hi] using hp.1
    rw [ite_eq_right hi,abs_of_nonneg hp']
    field_simp [Real.pi_ne_zero]

theorem cylindricalWeight_on_chart (δ : ℝ) (i : Fin (n+1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    R.cylindricalWeight δ ((R.chart i).toFun p) = Real.exp (δ * |p.1|) := by
  let w := outputHalfPlaneCoordinate d ((R.chart i).toFun p)
  have hOne : R.collarCutoff i w = 1 := R.collarCutoff_on_chart i hp
  have hN : R.collarCutoff i w ≠ 0 := by rw [hOne]; exact one_ne_zero
  have hSum : ∑ j : Fin (n+1), R.collarCutoff j w * R.endLength j w =
      R.collarCutoff i w * R.endLength i w := by
    apply Finset.sum_eq_single i
    · intro j _ hij
      rw [R.collarCutoff_other_zero hij.symm hN,zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  change Real.exp (δ * ∑ j : Fin (n+1), R.collarCutoff j w * R.endLength j w) = _
  rw [hSum,hOne,one_mul,R.endLength_on_chart i hp]

/-- A positive weight diverges along either end, at every fixed strip time. -/
theorem cylindricalWeight_tendsto_end (δ : ℝ) (hδ : 0 < δ) (i : Fin (n+1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun s ↦ R.cylindricalWeight δ ((R.chart i).toFun (s,t)))
      (endFilter (decide (i = 0))) atTop := by
  by_cases hi : i = 0
  · have h := Real.tendsto_exp_atTop.comp
      ((tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot).const_mul_atBot_of_neg (neg_lt_zero.mpr hδ))
    have hFilter : endFilter (decide (i = 0)) = (atBot : Filter ℝ) := by simp [endFilter,hi]
    rw [hFilter]
    refine h.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    have hStrip : (s,t) ∈ endHalfStrip (decide (i = 0)) := by
      simpa [endHalfStrip,hi] using And.intro hs ht
    change Real.exp (-δ * s) = _
    rw [R.cylindricalWeight_on_chart δ i hStrip,abs_of_nonpos hs,neg_mul,mul_neg]
  · have h := Real.tendsto_exp_atTop.comp
      ((tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_mul_atTop hδ)
    have hFilter : endFilter (decide (i = 0)) = (atTop : Filter ℝ) := by simp [endFilter,hi]
    rw [hFilter]
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hStrip : (s,t) ∈ endHalfStrip (decide (i = 0)) := by
      simpa [endHalfStrip,hi] using And.intro hs ht
    change Real.exp (δ * s) = _
    rw [R.cylindricalWeight_on_chart δ i hStrip,abs_of_nonneg hs]

private def cylindricalDensity (z : ℂ) : ℝ≥0∞ := by
  classical
  exact d.surface.piecewise (fun z ↦ ENNReal.ofReal ((normSq (R.firstSourceVector z))⁻¹)) (fun _ ↦ 1) z

private theorem cylindricalDensity_eq {z : ℂ} (hz : z ∈ d.surface) :
    R.cylindricalDensity z = ENNReal.ofReal ((normSq (R.firstSourceVector z))⁻¹) := by
  classical
  unfold cylindricalDensity
  exact Set.piecewise_eq_of_mem _ _ _ hz

private theorem firstSourceVector_normSq_pos {z : ℂ} (hz : z ∈ d.surface) :
    0 < normSq (R.firstSourceVector z) := by
  rw [normSq_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (R.firstSourceVector_ne_zero hz)) _

private theorem densityReal_contDiffOn :
    ContDiffOn ℝ ∞ (fun z ↦ (normSq (R.firstSourceVector z))⁻¹) d.surface := by
  intro z hz
  have h := contDiff_complexNormSq.contDiffAt.comp z (R.firstSourceVector_contDiffAt hz)
  exact (h.inv (R.firstSourceVector_normSq_pos hz).ne').contDiffWithinAt

private theorem cylindricalDensity_measurable : Measurable R.cylindricalDensity := by
  classical
  have hMeas : MeasurableSet d.surface :=
    isClosed_closedBall.measurableSet.diff (finite_range d.puncture).measurableSet
  have hCont : ContinuousOn (fun z ↦ ENNReal.ofReal ((normSq (R.firstSourceVector z))⁻¹)) d.surface :=
    ENNReal.continuous_ofReal.comp_continuousOn R.densityReal_contDiffOn.continuousOn
  exact hCont.measurable_piecewise continuous_const.continuousOn hMeas

/-- The original disc's source frame, Euclidean-area density and exponential end weight. -/
def polygonSobolevData (δ : ℝ) : SobolevData where
  first := R.firstSourceVector
  second z := I * R.firstSourceVector z
  density := R.cylindricalDensity
  weight := R.cylindricalWeight δ

theorem polygonSobolevData_valid (δ : ℝ) : (R.polygonSobolevData δ).Valid d := by
  refine ⟨?_,?_,?_,?_,R.cylindricalDensity_measurable,?_⟩
  · exact fun z hz ↦ (R.firstSourceVector_contDiffAt hz).contDiffWithinAt
  · exact fun z hz ↦ (contDiffAt_const.mul (R.firstSourceVector_contDiffAt hz)).contDiffWithinAt
  · exact fun z hz ↦ (R.cylindricalWeight_contDiffAt δ hz).contDiffWithinAt
  · refine R.densityReal_contDiffOn.congr (fun z hz ↦ ?_)
    change (R.cylindricalDensity z).toReal = _
    rw [R.cylindricalDensity_eq hz,ENNReal.toReal_ofReal (inv_nonneg.mpr (R.firstSourceVector_normSq_pos hz).le)]
  · intro z hz
    refine ⟨Real.exp_pos _,?_,?_,R.firstSourceVector_bijective hz⟩
    · change 0 < R.cylindricalDensity z
      rw [R.cylindricalDensity_eq hz]
      exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (R.firstSourceVector_normSq_pos hz))
    · change R.cylindricalDensity z < ⊤
      rw [R.cylindricalDensity_eq hz]
      exact ENNReal.ofReal_lt_top

theorem polygonSobolevData_density_mul (δ : ℝ) {z : ℂ} (hz : z ∈ d.surface) :
    (R.polygonSobolevData δ).density z * ENNReal.ofReal (‖(R.polygonSobolevData δ).first z‖ ^ 2) = 1 := by
  change R.cylindricalDensity z * ENNReal.ofReal (‖R.firstSourceVector z‖ ^ 2) = 1
  have hPos := R.firstSourceVector_normSq_pos hz
  rw [R.cylindricalDensity_eq hz,← normSq_eq_norm_sq,← ENNReal.ofReal_mul (inv_nonneg.mpr hPos.le),
    inv_mul_cancel₀ hPos.ne',ENNReal.ofReal_one]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I₀ : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I₀ ∞ M]
  {form : SmoothTwoForm I₀ M}

/-- The exact cylindrical norm on a polygon with these same marked end charts. -/
theorem polygonSobolevData_cylindricalOnEnds (D : Perturbation (form := form) d) (δ : ℝ)
    (hD : ∀ i, EqOn (D.endChart i).toFun (R.chart i).toFun (endHalfStrip (decide (i = 0)))) :
    CylindricalOnEnds D (R.polygonSobolevData δ) δ := by
  intro i p hp
  dsimp only
  have hp' : p ∈ endHalfStrip (decide (i = 0)) := interior_subset hp
  have hNear : ∀ᶠ q in 𝓝 p, q ∈ endHalfStrip (decide (i = 0)) :=
    mem_interior_iff_mem_nhds.1 hp
  have hEq : (D.endChart i).toFun =ᶠ[𝓝 p] (R.chart i).toFun :=
    hNear.mono (fun _ h ↦ hD i h)
  have hDer : fderiv ℝ (D.endChart i).toFun p = fderiv ℝ (R.chart i).toFun p := hEq.fderiv_eq
  rw [hD i hp',hDer]
  have hFirst : (R.polygonSobolevData δ).first ((R.chart i).toFun p) = fderiv ℝ (R.chart i).toFun p (1,0) := by
    change R.firstSourceVector ((R.chart i).toFun p) = _
    rw [R.firstSourceVector_on_chart i hp',R.chart_fderiv_apply i hp,equivRealProdCLM_symm_apply]
    simp
  refine ⟨hFirst,?_,?_,R.cylindricalWeight_on_chart δ i hp'⟩
  · change I * (R.polygonSobolevData δ).first ((R.chart i).toFun p) = _
    rw [hFirst,(R.chart i).conformal p hp]
  · rw [← hFirst]
    exact R.polygonSobolevData_density_mul δ ((R.chart i).mapsTo_surface hp')

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

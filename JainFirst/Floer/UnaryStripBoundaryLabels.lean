module

public import JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.NativeInterface.V2.TriangleGauge
import all TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Boundary labels of the unary strip perturbations

The increasing Cayley coordinate on the boundary circle identifies the side
preceding the input with strip time zero and the wrapped side with time one.
-/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.UnaryStrip

open JainFirst.NativeInterface.V2

private theorem unaryInputAngle_mem (d : PolygonDomain 1) :
    d.angle 1 - d.angle 0 ∈ Ioo 0 (2 * Real.pi) :=
  ⟨sub_pos.mpr (d.ordered (by decide : (0 : Fin 2) < 1)),
    (sub_le_self _ (d.angle_nonneg 0)).trans_lt (d.angle_lt 1)⟩

private theorem fromDisc_phase_div (d : PolygonDomain 1) {a : ℝ}
    (ha : a - d.angle 0 ∈ Ioo 0 (2 * Real.pi)) :
    fromDisc (phase a / d.puncture 0) = (boundaryCayleyCoordinate (a - d.angle 0) : ℂ) := by
  change fromDisc (phase a / phase (d.angle 0)) = _
  rw [← phase_sub, phase_eq_cayley ha]
  exact I_mul_one_add_sub_I_div_add_I_div_one_sub
    (add_I_ne_zero_of_im_nonneg (by simp))

private theorem unaryUpperCoordinate_phase (d : PolygonDomain 1) {a : ℝ}
    (ha : a - d.angle 0 ∈ Ioo 0 (2 * Real.pi)) :
    unaryUpperCoordinate d (phase a) =
      ((boundaryCayleyCoordinate (a - d.angle 0) -
        boundaryCayleyCoordinate (d.angle 1 - d.angle 0) : ℝ) : ℂ) := by
  unfold unaryUpperCoordinate normalizedInput
  have hr : fromDisc (d.puncture 1 / d.puncture 0) =
      (boundaryCayleyCoordinate (d.angle 1 - d.angle 0) : ℂ) :=
    fromDisc_phase_div d (unaryInputAngle_mem d)
  rw [fromDisc_phase_div d ha, hr, Complex.ofReal_sub]

private theorem stripLog_im_argument (w : ℂ) :
    (stripLog w).im = -(-Complex.I * w).arg / Real.pi + 1 / 2 := by
  simp [stripLog, Complex.div_ofReal_im, Complex.log_im]

private theorem unaryTime_eq_zero_of_upper_neg (d : PolygonDomain 1) {z : ℂ} {x : ℝ}
    (hx : x < 0) (hw : unaryUpperCoordinate d z = (x : ℂ)) : unaryTime d z = 0 := by
  have harg : (-Complex.I * (x : ℂ)).arg = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp [Complex.mul_re],
      by simpa [Complex.mul_im] using neg_pos.mpr hx⟩
  change (stripLog (unaryUpperCoordinate d z)).im = 0
  rw [hw, stripLog_im_argument, harg]
  field_simp [Real.pi_ne_zero]
  ring

private theorem unaryTime_eq_one_of_upper_pos (d : PolygonDomain 1) {z : ℂ} {x : ℝ}
    (hx : 0 < x) (hw : unaryUpperCoordinate d z = (x : ℂ)) : unaryTime d z = 1 := by
  have harg : (-Complex.I * (x : ℂ)).arg = -(Real.pi / 2) :=
    Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨by simp [Complex.mul_re],
      by simpa [Complex.mul_im] using neg_neg_of_pos hx⟩
  change (stripLog (unaryUpperCoordinate d z)).im = 1
  rw [hw, stripLog_im_argument, harg]
  field_simp [Real.pi_ne_zero]
  ring

/-- The lower strip edge is the polygon side preceding the input mark. -/
theorem unaryTime_onSide_one (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.side 1) :
    unaryTime d z = 0 := by
  obtain ⟨a, ha, rfl⟩ := hz
  change a ∈ Ioo (d.angle 0) (d.angle 1) at ha
  have hlt : a - d.angle 0 < d.angle 1 - d.angle 0 := sub_lt_sub_right ha.2 _
  have ham : a - d.angle 0 ∈ Ioo 0 (2 * Real.pi) :=
    ⟨sub_pos.mpr ha.1, hlt.trans (unaryInputAngle_mem d).2⟩
  exact unaryTime_eq_zero_of_upper_neg d
    (sub_neg.mpr (strictMonoOn_boundaryCayleyCoordinate ham (unaryInputAngle_mem d) hlt))
    (unaryUpperCoordinate_phase d ham)

/-- The upper strip edge is the wrapped polygon side preceding the output mark. -/
theorem unaryTime_onSide_zero (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.side 0) :
    unaryTime d z = 1 := by
  obtain ⟨a, ha, rfl⟩ := hz
  change a ∈ Ioo (d.angle 1 - 2 * Real.pi) (d.angle 0) at ha
  have hlt : d.angle 1 - d.angle 0 < a + 2 * Real.pi - d.angle 0 := by linarith [ha.1]
  have ham : a + 2 * Real.pi - d.angle 0 ∈ Ioo 0 (2 * Real.pi) :=
    ⟨(unaryInputAngle_mem d).1.trans hlt, by linarith [ha.2]⟩
  have hperiod : phase (a + 2 * Real.pi) = phase a :=
    congrArg Subtype.val (Circle.exp_add_two_pi a)
  change unaryTime d (phase a) = 1
  rw [← hperiod]
  exact unaryTime_eq_one_of_upper_pos d
    (sub_pos.mpr (strictMonoOn_boundaryCayleyCoordinate (unaryInputAngle_mem d) ham hlt))
    (unaryUpperCoordinate_phase d ham)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Pair endpoint structures give the corresponding unary polygon boundary structures. -/
theorem polygonData_boundaryStructure (D : StripData form) (d : PolygonDomain 1)
    (J₀ J₁ : SmoothAlmostComplexStructure I M)
    (h₀ : ∀ x, D.complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x)
    (h₁ : ∀ x, D.complexStructure.tangentEndomorphism (1, x) = J₁.toEndomorphism x)
    (i : Fin 2) {z : ℂ} (hz : z ∈ d.side i) :
    (polygonData D d).complexStructure z = if i = 0 then J₁ else J₀ := by
  fin_cases i
  · change z ∈ d.side 0 at hz
    change (polygonData D d).complexStructure z = J₁
    ext x v
    change ((polygonData D d).complexStructure z).toEndomorphism x v = J₁.toEndomorphism x v
    rw [polygonData_endomorphism, unaryTime_onSide_zero d hz, h₁]
  · change z ∈ d.side 1 at hz
    change (polygonData D d).complexStructure z = J₀
    ext x v
    change ((polygonData D d).complexStructure z).toEndomorphism x v = J₀.toEndomorphism x v
    rw [polygonData_endomorphism, unaryTime_onSide_one d hz, h₀]

end JainFirst.Floer.UnaryStrip

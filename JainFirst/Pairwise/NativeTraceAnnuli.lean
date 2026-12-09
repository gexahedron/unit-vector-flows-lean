module

public import JainFirst.Pairwise.NativeCompletedTrace
public import JainFirst.Pairwise.NativeSurgeryAnnulus

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift NativeSurgeryHandle

set_option backward.isDefEq.respectTransparency false

/-- The horizontal planar coordinate of a fixed incoming section. -/
def incomingFacePlanar (R κ : ℝ) (ν : ℂ) (q : ℝ) : ℂ :=
  ⟨-ν.im * (2 * q - 4 * R * (κ + 1)), 4 * R * (κ + 1) * ν.im⟩

/-- The actual section of the completed source corresponding to the specified
native annulus parameter. The sign fixes the original torus or sphere branch. -/
def incomingFacePoint {R : ℝ} (hR : 0 < R) (κ : ℝ) (hκ : κ ^ 2 = 1)
    (ν : ℂ) (q : ℝ) (hq : 5 * R < q) (t : I) : completedTraceDomain :=
  incomingTraceCoordinates hR κ hκ
    ⟨(q, -κ * collarCoordinate t / (2 * ν.im)), hq⟩

theorem continuous_incomingFacePoint {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) (ν : ℂ) (q : ℝ) (hq : 5 * R < q) :
    Continuous (incomingFacePoint hR κ hκ ν q hq) := by
  apply (continuous_incomingTraceCoordinates hR κ hκ).comp
  apply Continuous.subtype_mk
  dsimp [collarCoordinate]
  fun_prop

/-- The torus face in the actual complex trace has exactly the prescribed phase. -/
theorem completedLocalTrace_torus_face {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0)
    (q : ℝ) (hq : 5 * R < q) (t : I) :
    completedLocalTrace R ν (incomingFacePoint hR (-1) (by norm_num) ν q hq t) =
      (incomingFacePlanar R (-1) ν q, (collarCoordinate t : ℂ)) := by
  unfold incomingFacePoint
  rw [completedLocalTrace_incoming_coordinates hR _ _ hν]
  apply Prod.ext
  · rfl
  · apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
      rw [hν] <;> field_simp [hνi] <;> ring

/-- The sphere face has the opposite reduced height, as required by the
antidiagonal sphere parameter in the attaching map. -/
theorem completedLocalTrace_sphere_face {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0)
    (q : ℝ) (hq : 5 * R < q) (t : I) :
    completedLocalTrace R ν (incomingFacePoint hR 1 (by norm_num) ν q hq t) =
      (incomingFacePlanar R 1 ν q, -Complex.I * (collarCoordinate t : ℂ)) := by
  unfold incomingFacePoint
  rw [completedLocalTrace_incoming_coordinates hR _ _ hν]
  apply Prod.ext
  · rfl
  · apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;>
      rw [hν] <;> field_simp [hνi] <;> ring

/-- The torus attaching annulus as actual points of the lifted trace source. -/
def torusTraceAnnulus {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q)
    (a : Annulus) : completedCircleTraceDomain hR ν × Circle :=
  (⟨incomingFacePoint hR (-1) (by norm_num) ν q hq a.2, by
    change |(completedLocalTrace R ν _).2.im| < 2
    rw [completedLocalTrace_torus_face hR hν hνi q hq]
    norm_num⟩, a.1)

/-- The sphere attaching annulus as actual points of the same lifted trace source. -/
def sphereTraceAnnulus {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q)
    (a : Annulus) : completedCircleTraceDomain hR ν × Circle :=
  (⟨incomingFacePoint hR 1 (by norm_num) ν q hq a.2, by
    change |(completedLocalTrace R ν _).2.im| < 2
    rw [completedLocalTrace_sphere_face hR hν hνi q hq]
    have hb := collarCoordinate_bound a.2
    simp only [Complex.mul_im, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul,
      neg_mul, one_mul, zero_add, abs_neg]
    exact abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩, a.1)

theorem continuous_torusTraceAnnulus {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q) :
    Continuous (torusTraceAnnulus hR hν hνi q hq) :=
  (((continuous_incomingFacePoint hR (-1) (by norm_num) ν q hq).comp
    continuous_snd).subtype_mk _).prodMk continuous_fst

theorem continuous_sphereTraceAnnulus {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q) :
    Continuous (sphereTraceAnnulus hR hν hνi q hq) :=
  (((continuous_incomingFacePoint hR 1 (by norm_num) ν q hq).comp
    continuous_snd).subtype_mk _).prodMk continuous_fst

private theorem circle_exp_pi : Circle.exp Real.pi = -1 := by
  apply Subtype.ext
  simpa only [Circle.coe_exp, Circle.coe_neg, Circle.coe_one] using Complex.exp_pi_mul_I

/-- The existing native torus attaching map is literally a face of the
completed trace, at its own fixed planar coordinate. -/
theorem completedCircleTrace_torus_annulus {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q)
    (a : Annulus) :
    completedCircleTrace hR ν (torusTraceAnnulus hR hν hνi q hq a) =
      (incomingFacePlanar R (-1) ν q, torusAmbient (torusAttach a)) := by
  rw [torusAttach_native_lift]
  have hc := completedLocalTrace_torus_face hR hν hνi q hq a.2
  dsimp only [completedCircleTrace, complexCircleLift, completedCircleTraceGraph,
    torusTraceAnnulus, complexLiftHeight]
  simp only [hc, Complex.ofReal_im, Complex.ofReal_re, zero_div]
  rw [Circle.exp_add, circle_exp_pi, neg_one_mul]
  rfl

/-- The existing native sphere attaching map is the other literal face of
the same completed trace. The height sign agrees with the sphere parameter. -/
theorem completedCircleTrace_sphere_annulus {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q)
    (a : Annulus) :
    completedCircleTrace hR ν (sphereTraceAnnulus hR hν hνi q hq a) =
      (incomingFacePlanar R 1 ν q, sphereAmbient (sphereAttach a)) := by
  rw [sphereAttach_native_lift]
  have hc := completedLocalTrace_sphere_face hR hν hνi q hq a.2
  dsimp only [completedCircleTrace, complexCircleLift, completedCircleTraceGraph,
    sphereTraceAnnulus, complexLiftHeight]
  simp only [hc, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_mul, mul_zero, neg_mul, one_mul, sub_zero, zero_add,
    add_zero, circle_exp_pi]
  apply Prod.ext
  · rfl
  · apply congrArg (fun h : Height => (lift (h, -1) a.1).val)
    apply Subtype.ext
    change -(collarCoordinate a.2) / 2 = -(collarCoordinate a.2 / 2)
    ring

/-- The actual lifted torus face is a closed embedding. -/
theorem completedCircleTrace_torus_annulus_isClosedEmbedding {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q) :
    IsClosedEmbedding (completedCircleTrace hR ν ∘ torusTraceAnnulus hR hν hνi q hq) := by
  apply ((contMDiff_completedCircleTrace hR ν).continuous.comp
    (continuous_torusTraceAnnulus hR hν hνi q hq)).isClosedEmbedding
  intro a b hab
  change completedCircleTrace hR ν (torusTraceAnnulus hR hν hνi q hq a) =
    completedCircleTrace hR ν (torusTraceAnnulus hR hν hνi q hq b) at hab
  rw [completedCircleTrace_torus_annulus, completedCircleTrace_torus_annulus] at hab
  exact torusAttach_injective (torusAmbient_injective (congrArg Prod.snd hab))

/-- The actual lifted sphere face is a closed embedding. -/
theorem completedCircleTrace_sphere_annulus_isClosedEmbedding {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q) :
    IsClosedEmbedding (completedCircleTrace hR ν ∘ sphereTraceAnnulus hR hν hνi q hq) := by
  apply ((contMDiff_completedCircleTrace hR ν).continuous.comp
    (continuous_sphereTraceAnnulus hR hν hνi q hq)).isClosedEmbedding
  intro a b hab
  change completedCircleTrace hR ν (sphereTraceAnnulus hR hν hνi q hq a) =
    completedCircleTrace hR ν (sphereTraceAnnulus hR hν hνi q hq b) at hab
  rw [completedCircleTrace_sphere_annulus, completedCircleTrace_sphere_annulus] at hab
  exact sphereAttach_injective (sphereAmbient_injective (congrArg Prod.snd hab))

end JainFirst.Pairwise.GraphTrace

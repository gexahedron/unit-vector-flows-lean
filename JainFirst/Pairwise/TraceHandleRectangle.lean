module

public import JainFirst.Pairwise.NativeTraceAnnuli

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open NativeSurgeryHandle

set_option backward.isDefEq.respectTransparency false

/-- The two incoming annuli have opposite time coordinates and the same
circle coordinate on the actual completed source. -/
theorem incomingFacePoint_opposite {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (q : ℝ) (hq : 5 * R < q) (t : I) :
    (incomingFacePoint hR (-1) (by norm_num) ν q hq t).val =
      (-(incomingFacePoint hR 1 (by norm_num) ν q hq t).val.1,
        (incomingFacePoint hR 1 (by norm_num) ν q hq t).val.2) := by
  apply Prod.ext
  · simp [incomingFacePoint, incomingTraceCoordinates, incomingRadius, neg_div]
  · apply Subtype.ext
    apply Complex.ext <;>
      simp [incomingFacePoint, incomingTraceCoordinates, incomingCirclePoint, incomingRadius, neg_div]

/-- The rectangle between the two attaching annuli lies on one ordinary
completed source: only the time coordinate is interpolated. -/
def traceHandleRectangle {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (q : ℝ) (hq : 5 * R < q) (p : I × I) : completedTraceDomain :=
  ⟨((2 * (p.1 : ℝ) - 1) * (incomingFacePoint hR 1 (by norm_num) ν q hq p.2).val.1,
    (incomingFacePoint hR 1 (by norm_num) ν q hq p.2).val.2),
    (incomingFacePoint hR 1 (by norm_num) ν q hq p.2).property⟩

theorem traceHandleRectangle_zero {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (q : ℝ) (hq : 5 * R < q) (t : I) :
    traceHandleRectangle hR ν q hq (0,t) =
      incomingFacePoint hR (-1) (by norm_num) ν q hq t := by
  apply Subtype.ext
  rw [incomingFacePoint_opposite]
  simp [traceHandleRectangle]

theorem traceHandleRectangle_one {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (q : ℝ) (hq : 5 * R < q) (t : I) :
    traceHandleRectangle hR ν q hq (1,t) =
      incomingFacePoint hR 1 (by norm_num) ν q hq t := by
  apply Subtype.ext
  norm_num [traceHandleRectangle]

theorem continuous_traceHandleRectangle {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (q : ℝ) (hq : 5 * R < q) : Continuous (traceHandleRectangle hR ν q hq) := by
  have hc := (continuous_subtype_val.comp
    (continuous_incomingFacePoint hR 1 (by norm_num) ν q hq)).comp
      (continuous_snd : Continuous (Prod.snd : I × I → I))
  apply Continuous.subtype_mk
  exact (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
    continuous_const).mul hc.fst).prodMk hc.snd

/-- A fixed rational expression in the actual circle coordinates recovers
the annulus coordinate on the entire connecting rectangle. -/
def traceAnnulusReadout (ν : ℂ) (q : ℝ) (p : completedTraceDomain) : ℝ :=
  -2 * ν.im * q * (p.val.2 : ℂ).im / (p.val.2 : ℂ).re

theorem traceHandleRectangle_readout {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q) (p : I × I) :
    traceAnnulusReadout ν q (traceHandleRectangle hR ν q hq p) = collarCoordinate p.2 := by
  have hqp : 0 < q := by linarith
  have hr := (incomingRadius_pos (q, -collarCoordinate p.2 / (2 * ν.im)) hqp).ne'
  change -2 * ν.im * q *
    (1 * (-1 * collarCoordinate p.2 / (2 * ν.im)) /
      incomingRadius (q, -1 * collarCoordinate p.2 / (2 * ν.im))) /
    (q / incomingRadius (q, -1 * collarCoordinate p.2 / (2 * ν.im))) = _
  simp only [one_mul, neg_one_mul]
  generalize incomingRadius (q, -collarCoordinate p.2 / (2 * ν.im)) = r at *
  field_simp [hνi, hqp.ne', hr]

theorem traceHandleRectangle_injective {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q) :
    Function.Injective (traceHandleRectangle hR ν q hq) := by
  rintro ⟨u,t⟩ ⟨v,s⟩ he
  have hd := congrArg (traceAnnulusReadout ν q) he
  rw [traceHandleRectangle_readout hR hνi, traceHandleRectangle_readout hR hνi] at hd
  have hts : t = s := by
    apply Subtype.ext
    dsimp [collarCoordinate] at hd
    linarith
  subst s
  have ht := congrArg (fun p : completedTraceDomain => p.val.1) he
  have hr := incomingRadius_pos (q, -collarCoordinate t / (2 * ν.im)) (by linarith : 0 < q)
  change (2 * (u : ℝ) - 1) *
    (1 * incomingRadius (q, -1 * collarCoordinate t / (2 * ν.im))) =
    (2 * (v : ℝ) - 1) *
      (1 * incomingRadius (q, -1 * collarCoordinate t / (2 * ν.im))) at ht
  simp only [one_mul, neg_one_mul] at ht
  have huv : u = v := by
    apply Subtype.ext
    have hc := mul_right_cancel₀ hr.ne' ht
    linarith
  cases huv
  rfl

/-- The compact rectangle is embedded in the actual completed source. -/
theorem traceHandleRectangle_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q) :
    IsClosedEmbedding (traceHandleRectangle hR ν q hq) :=
  (continuous_traceHandleRectangle hR ν q hq).isClosedEmbedding
    (traceHandleRectangle_injective hR hνi q hq)

/-- The actual circular-fibre handle, with source I times the native annulus. -/
def traceAnnularHandle {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (q : ℝ) (hq : 5 * R < q) (p : I × Annulus) : completedTraceDomain × Circle :=
  (traceHandleRectangle hR ν q hq (p.1,p.2.2), p.2.1)

theorem continuous_traceAnnularHandle {R : ℝ} (hR : 0 < R) (ν : ℂ)
    (q : ℝ) (hq : 5 * R < q) : Continuous (traceAnnularHandle hR ν q hq) :=
  ((continuous_traceHandleRectangle hR ν q hq).comp
    (continuous_fst.prodMk continuous_snd.snd)).prodMk continuous_snd.fst

theorem traceAnnularHandle_isClosedEmbedding {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q) :
    IsClosedEmbedding (traceAnnularHandle hR ν q hq) := by
  apply (continuous_traceAnnularHandle hR ν q hq).isClosedEmbedding
  rintro ⟨u, v, t⟩ ⟨u', v', t'⟩ he
  have ht := traceHandleRectangle_injective hR hνi q hq (congrArg Prod.fst he)
  have hv := congrArg Prod.snd he
  change (u,t) = (u',t') at ht
  change v = v' at hv
  exact Prod.ext (congrArg (fun z : I × I => z.1) ht)
    (Prod.ext hv (congrArg (fun z : I × I => z.2) ht))

theorem traceAnnularHandle_zero {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q)
    (a : Annulus) :
    traceAnnularHandle hR ν q hq (0,a) =
      ((torusTraceAnnulus hR hν hνi q hq a).1.val, a.1) := by
  exact Prod.ext (traceHandleRectangle_zero hR ν q hq a.2) rfl

theorem traceAnnularHandle_one {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνi : ν.im ≠ 0) (q : ℝ) (hq : 5 * R < q)
    (a : Annulus) :
    traceAnnularHandle hR ν q hq (1,a) =
      ((sphereTraceAnnulus hR hν hνi q hq a).1.val, a.1) := by
  exact Prod.ext (traceHandleRectangle_one hR ν q hq a.2) rfl

end JainFirst.Pairwise.GraphTrace

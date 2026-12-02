module

public import JainFirst.Pairwise.TraceHandleRectangleBounds
public import JainFirst.Pairwise.NativeComplexBand

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.GraphTrace

open NativeSurgeryHandle

set_option backward.isDefEq.respectTransparency false

theorem unitDiagonal_im_ne_zero {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1) : ν.im ≠ 0 := by
  intro hi
  simp [Complex.normSq_apply, hν, hi] at hunit

/-- Every point of the actual compact handle belongs to the single native
longitude chart. The membership facts are consequences of the explicit bound. -/
def traceHandleComplexBand {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (p : I × I) : complexLongitudeDomain :=
  ⟨⟨completedLocalTrace R ν (traceHandleRectangle hR ν q hq p), by
    have hn := traceHandleRectangle_second_norm_le hR hν hunit q hq hq1 p
    exact (Complex.abs_im_le_norm _).trans hn |>.trans_lt (by norm_num)⟩, by
    have hn := traceHandleRectangle_second_norm_le hR hν hunit q hq hq1 p
    have hp := Real.two_le_pi
    exact (Complex.abs_re_le_norm _).trans hn |>.trans_lt (by linarith)⟩

theorem continuous_traceHandleComplexBand {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) :
    Continuous (traceHandleComplexBand hR hν hunit q hq hq1) :=
  (((contMDiff_completedLocalTrace hR ν).continuous.comp
    (continuous_traceHandleRectangle hR ν q hq)).subtype_mk _).subtype_mk _

/-- The actual native connecting handle with its compact I times annulus source. -/
def nativeTraceHandle {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (p : I × Annulus) :
    ℂ × (UnitSphere × UnitSphere) :=
  nativeComplexBandLift (traceHandleComplexBand hR hν hunit q hq hq1 (p.1,p.2.2), p.2.1)

theorem continuous_nativeTraceHandle {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) :
    Continuous (nativeTraceHandle hR hν hunit q hq hq1) :=
  nativeComplexBandLift_isEmbedding.continuous.comp
    (((continuous_traceHandleComplexBand hR hν hunit q hq hq1).comp
      (continuous_fst.prodMk continuous_snd.snd)).prodMk continuous_snd.fst)

theorem nativeTraceHandle_injective {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) :
    Function.Injective (nativeTraceHandle hR hν hunit q hq hq1) := by
  rintro ⟨u,v,t⟩ ⟨u',v',t'⟩ he
  have hb := nativeComplexBandLift_isEmbedding.injective he
  have hc := congrArg (fun z : complexLongitudeDomain × Circle => z.1.val.val) hb
  have hn : ν ≠ 0 := by intro h; simp [h] at hunit
  have hs := completedLocalTrace_injective hR hn hc
  have ht := traceHandleRectangle_injective hR (unitDiagonal_im_ne_zero hν hunit) q hq hs
  have hv := congrArg Prod.snd hb
  change (u,t) = (u',t') at ht
  change v = v' at hv
  exact Prod.ext (congrArg (fun z : I × I => z.1) ht)
    (Prod.ext hv (congrArg (fun z : I × I => z.2) ht))

/-- The entire native compact handle is a closed embedding, including both
attaching faces, with no supplied immersion or topology witness. -/
theorem nativeTraceHandle_isClosedEmbedding {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) :
    IsClosedEmbedding (nativeTraceHandle hR hν hunit q hq hq1) :=
  (continuous_nativeTraceHandle hR hν hunit q hq hq1).isClosedEmbedding
    (nativeTraceHandle_injective hR hν hunit q hq hq1)

/-- Its torus face is exactly the existing native torus annulus. -/
theorem nativeTraceHandle_zero {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (a : Annulus) :
    nativeTraceHandle hR hν hunit q hq hq1 (0,a) =
      (incomingFacePlanar R (-1) ν q, torusAmbient (torusAttach a)) := by
  have he := completedCircleTrace_torus_annulus hR hν
    (unitDiagonal_im_ne_zero hν hunit) q hq a
  simpa only [nativeTraceHandle, nativeComplexBandLift, traceHandleComplexBand,
    traceHandleRectangle_zero, completedCircleTrace, completedCircleTraceGraph,
    torusTraceAnnulus] using he

/-- Its sphere face is exactly the existing native antidiagonal annulus. -/
theorem nativeTraceHandle_one {R : ℝ} (hR : 0 < R) {ν : ℂ}
    (hν : ν.re = -ν.im) (hunit : Complex.normSq ν = 1)
    (q : ℝ) (hq : 5 * R < q) (hq1 : 1 ≤ q) (a : Annulus) :
    nativeTraceHandle hR hν hunit q hq hq1 (1,a) =
      (incomingFacePlanar R 1 ν q, sphereAmbient (sphereAttach a)) := by
  have he := completedCircleTrace_sphere_annulus hR hν
    (unitDiagonal_im_ne_zero hν hunit) q hq a
  simpa only [nativeTraceHandle, nativeComplexBandLift, traceHandleComplexBand,
    traceHandleRectangle_one, completedCircleTrace, completedCircleTraceGraph,
    sphereTraceAnnulus] using he

end JainFirst.Pairwise.GraphTrace

module

public import JainFirst.Unconditional.ContinuationInjectivity.ReferenceDerivative
public import JainFirst.Unconditional.ContinuationInjectivity.KernelPhase

/-!
# Small-shift uniqueness for the original continuation reference phase

All inputs below are fields of the supplied original physical reference:
its actual tube, full-radius augmented inverse, original compact test,
centre agreement on that test support, and normalization against the
original longitudinal tangent. The extension kernel is an analytic tool;
the conclusion uses the original physical phase literally.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Uniqueness of small shifts for the supplied normalized physical
reference, with no additional local uniqueness or derivative premise. -/
theorem exists_same_reference_phase_unique_small_shift
    (u : Strip P input output)
    (S : SpatialStripTube I (M := M) δ planes)
    (test : InteriorPhaseTest E)
    (chart : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E)) (ModelWithCorners.prod IP I)
      (Point × E) (Point × M) ∞)
    (a₀ : ℝ)
    (hSource : chart.source = openStrip ×ˢ ball (0 : E) S.radius)
    (hGraph : (chart : Point × E → Point × M) = augmentedTube S)
    (hCentre : ∀ z ∈ tsupport test.cutoff,
      S.tube (z - (a₀, 0), 0) = stripMap u.map z)
    (hNorm : (∫ z, test.cutoff z * test.covector
      (S.frame 0 (z - (a₀, 0)) (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1) :
    ∃ ε > (0 : ℝ), ∃ U : Set C(Point, M), IsOpen U ∧
      shiftedPhysicalMap 0 u.map ∈ U ∧
      ∀ m ∈ U, ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
        physicalPhase test chart a₀ (ContinuousLinearEquiv.refl ℝ E)
          (physicalShift a m) = 0 →
        physicalPhase test chart a₀ (ContinuousLinearEquiv.refl ℝ E)
          (physicalShift b m) = 0 → a = b := by
  let m₀ := shiftedPhysicalMap 0 u.map
  have hm₀ (z : Point) : m₀ z = stripMap u.map z := by
    simp only [m₀, shiftedPhysicalMap, ContinuousMap.coe_mk, Prod.mk_zero_zero, sub_zero]
  have hInv (z : Point) (hz : z ∈ tsupport test.cutoff) :
      (z - (a₀, 0), stripMap u.map z) ∈ chart.target ∧
      chart.symm (z - (a₀, 0), stripMap u.map z) = (z - (a₀, 0), (0 : E)) := by
    have hw : z - (a₀, 0) ∈ openStrip := by
      change (z - (a₀, 0)).2 ∈ Ioo (0 : ℝ) 1
      simpa only [Prod.snd_sub, sub_zero] using
        (show z.2 ∈ Ioo (0 : ℝ) 1 from test.interior hz)
    have hs : (z - (a₀, 0), (0 : E)) ∈ chart.source := by
      rw [hSource]
      exact ⟨hw, mem_ball_self S.radius_pos⟩
    have he : chart (z - (a₀, 0), (0 : E)) =
        (z - (a₀, 0), stripMap u.map z) := by
      rw [hGraph]
      change (z - (a₀, 0), S.tube (z - (a₀, 0), 0)) = _
      rw [hCentre z hz]
    exact ⟨he ▸ chart.map_source hs, (congrArg chart.symm he).symm.trans (chart.left_inv hs)⟩
  have hDomain : m₀ ∈ physicalPhaseDomain test chart a₀ := by
    intro z hz
    rw [hm₀]
    exact (hInv z hz).1
  obtain ⟨K, hK, hOff, W, hW, hmW, hEq⟩ :=
    exists_same_reference_phase_kernel test chart a₀ m₀ hDomain
  let V : Set C(Point, M) := {m | ∀ z ∈ tsupport test.cutoff, (z, m z) ∈ W}
  have hV : IsOpen V := isOpen_compact_graph_neighbourhood test.compact.isCompact hW
  have hmV : m₀ ∈ V := hmW
  have hAgree (m : C(Point, M)) (hm : m ∈ V) :
      physicalPhase test chart a₀ (ContinuousLinearEquiv.refl ℝ E) m =
        stripShiftIntegral K (1, 0) m 0 :=
    (same_reference_kernel_integral_eq_phase test chart a₀ K m
      (fun z hz ↦ hOff z (m z) hz) (fun z hz ↦ hEq (z, m z) (hm z hz))).symm
  have hDiag (z : Point) : K (z, stripMap u.map z) = 0 := by
    by_cases hz : z ∈ tsupport test.cutoff
    · have hp : (z, stripMap u.map z) ∈ W := by simpa only [hm₀] using hmW z hz
      rw [hEq _ hp, (hInv z hz).2]
      simp only [map_zero, mul_zero]
    · exact hOff z _ hz
  have hZero : physicalPhase test chart a₀ (ContinuousLinearEquiv.refl ℝ E) m₀ = 0 := by
    rw [hAgree m₀ hmV, stripShiftIntegral]
    simp only [zero_smul, add_zero, hm₀, hDiag, integral_zero]
  have hSlope : (∫ z, fderiv ℝ (fun w ↦ K (w, m₀ z)) z ((-1 : ℝ), 0)) = 1 := by
    conv_rhs => rw [← hNorm]
    apply integral_congr_ae
    filter_upwards with z
    rw [hm₀]
    by_cases hz : z ∈ tsupport test.cutoff
    · have hi : z ∈ openStrip := test.interior hz
      have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
      have hClosed : closedStrip ∈ 𝓝 z :=
        mem_of_superset (hOpen.mem_nhds hi) (fun _ hw ↦ Ioo_subset_Icc_self hw)
      have hu : ContMDiffAt IP I ∞ (stripMap u.map) z := u.smooth.contMDiffAt hClosed
      have hPoint := original_reference_point_derivative S chart hSource hGraph a₀
        (stripMap u.map) hi hu (hCentre z hz) test.covector
      have hNear : ∀ᶠ r : ℝ in 𝓝 0, (z, stripMap u.map (z + r • (1, 0))) ∈ W := by
        have hc : Continuous (fun r : ℝ ↦ (z, stripMap u.map (z + r • (1, 0)))) :=
          continuous_const.prodMk ((SpatialStripTube.continuous_stripMap u.map).comp
            (continuous_const.add (continuous_id.smul continuous_const)))
        have hp : (z, stripMap u.map (z + (0 : ℝ) • (1, 0))) ∈ W := by
          simpa only [zero_smul, add_zero, hm₀] using hmW z hz
        exact hc.continuousAt (hW.mem_nhds hp)
      have hCurve : (fun r : ℝ ↦ K (z, stripMap u.map (z + r • (1, 0)))) =ᶠ[𝓝 0]
          (fun r : ℝ ↦ test.cutoff z * test.covector
            (chart.symm (z - (a₀, 0), stripMap u.map (z + r • (1, 0)))).2) := by
        filter_upwards [hNear] with r hr
        exact hEq _ hr
      exact partial_strip_derivative_of_zero_diagonal K hK (stripMap u.map) hu hDiag
        ((hPoint.const_mul (test.cutoff z)).congr_of_eventuallyEq hCurve)
    · have hSupport : tsupport (fun w ↦ K (w, stripMap u.map z)) ⊆ tsupport test.cutoff :=
        (isClosed_tsupport test.cutoff).closure_subset_iff.2
          (support_subset_iff'.2 fun w hw ↦ hOff w _ hw)
      rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hz (hSupport h)), zero_apply,
        image_eq_zero_of_notMem_tsupport hz, zero_mul]
  exact exists_unique_small_shift_of_fixed_kernel
    (physicalPhase test chart a₀ (ContinuousLinearEquiv.refl ℝ E)) m₀ K
    (hK.of_le (by simp)) test.compact.isCompact hOff hV hmV hAgree hZero hSlope

end JainFirst.Unconditional.ContinuationInjectivity

module

public import JainFirst.Pairwise.NativeRestoredStageDisplacement
public import JainFirst.Floer.NativeStripC0SmoothStage
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Floer.CompactStripShift
import all JainFirst.NativeStripShiftMass

/-!
# Actual two-ended convergence of the retained ordinary-stage corrections

The original corrected native strips converge, after the two prescribed
translations, to the same original components on every compact closed
strip window.  The uniform statement holds for every correction packet;
no continuity of a selection in the neck parameter is assumed.
The fixed native equation then upgrades these actual value limits to
all physical derivatives, including windows meeting the boundary.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageGluing.Frames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => Dt → UnitSphere
local notation "Point" => ℝ × ℝ
local notation "Iₛ" => sphereProductModel Dt

variable {axes₀ : Dart E → Vec3} {ε₀ : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε₀} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes₀ F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {δ : ℝ} {hw : StageWeight G φ P δ}

/-- The two whole outer regions stay uniformly close to the literal
translations of the same original component strips. -/
theorem eventually_retainedStageCorrection_outer_displacement
    (W : RetainedFrames G φ hw u v) {M r rate amplitude ε : ℝ}
    (hRate : 0 < rate) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (C : RestoredStageCorrectionData (W.restored R hR) M r rate amplitude),
      (∀ z ∈ Floer.closedStrip, z.1 ≤ -1 →
        dist (stripMap (retainedStageCorrection_nativeStrip G φ W R hR C).map z)
          (stripMap u.map (z + (R, 0))) < ε) ∧
      (∀ z ∈ Floer.closedStrip, 1 ≤ z.1 →
        dist (stripMap (retainedStageCorrection_nativeStrip G φ W R hR C).map z)
          (stripMap v.map (z - (R, 0))) < ε) := by
  filter_upwards [eventually_retainedStageCorrection_physical_displacement G φ W hRate hε]
    with R hD hR C
  have hPhysical := (W.restored R hR).construction.physical G φ P
  constructor
  · intro z hz hLeft
    rw [← hPhysical.2.2.2.2.2.1 z hz hLeft]
    exact hD hR C z hz
  · intro z hz hRight
    rw [← hPhysical.2.2.2.2.2.2.1 z hz hRight]
    exact hD hR C z hz

/-- One eventual threshold works on each closed window for all original
correction packets and both prescribed translations simultaneously. -/
theorem eventually_retainedStageCorrection_shifted_displacement
    (W : RetainedFrames G φ hw u v) {M r rate amplitude ε : ℝ}
    (hRate : 0 < rate) (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (C : RestoredStageCorrectionData (W.restored R hR) M r rate amplitude),
      ∀ z ∈ Floer.closedStrip, |z.1| ≤ a →
        dist (stripMap (retainedStageCorrection_nativeStrip G φ W R hR C).map (z - (R, 0)))
          (stripMap u.map z) < ε ∧
        dist (stripMap (retainedStageCorrection_nativeStrip G φ W R hR C).map (z + (R, 0)))
          (stripMap v.map z) < ε := by
  filter_upwards [eventually_retainedStageCorrection_outer_displacement G φ W hRate hε,
    eventually_ge_atTop (a + 1)] with R hOuter hLength hR C z hz ha
  have hL : z - (R, 0) ∈ Floer.closedStrip := by simpa [Floer.closedStrip] using hz
  have hR' : z + (R, 0) ∈ Floer.closedStrip := by simpa [Floer.closedStrip] using hz
  have hsL : (z - (R, 0)).1 ≤ -1 := by
    change z.1 - R ≤ -1
    linarith [(abs_le.1 ha).2]
  have hsR : 1 ≤ (z + (R, 0)).1 := by
    change 1 ≤ z.1 + R
    linarith [(abs_le.1 ha).1]
  constructor
  · simpa only [sub_add_cancel] using (hOuter hR C).1 _ hL hsL
  · simpa only [add_sub_cancel_right] using (hOuter hR C).2 _ hR' hsR

variable {G φ}

/-- All choices of the original corrections converge uniformly on any
compact subset of the closed strip after the two actual shifts. -/
theorem tendstoUniformlyOn_retainedStageCorrection_shifted
    (W : RetainedFrames G φ hw u v) {M r rate amplitude : ℝ} (hRate : 0 < rate)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, W.frames.start ≤ length i)
    (C : ∀ i, RestoredStageCorrectionData (W.restored (length i) (hNeck i)) M r rate amplitude)
    {K : Set Point} (hK : IsCompact K) (hStrip : K ⊆ Floer.closedStrip) :
    TendstoUniformlyOn
      (fun i z ↦ stripMap (retainedStageCorrection_nativeStrip G φ W _ (hNeck i) (C i)).map
        (z - (length i, 0))) (stripMap u.map) p K ∧
    TendstoUniformlyOn
      (fun i z ↦ stripMap (retainedStageCorrection_nativeStrip G φ W _ (hNeck i) (C i)).map
        (z + (length i, 0))) (stripMap v.map) p K := by
  obtain ⟨a, ha⟩ := hK.bddAbove_image
    (show ContinuousOn (fun z : Point ↦ |z.1|) K from continuous_fst.abs.continuousOn)
  constructor
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hLength.eventually
      (eventually_retainedStageCorrection_shifted_displacement G φ W hRate hε a)] with i hi
    intro z hz
    simpa only [dist_comm] using
      (hi (hNeck i) (C i) z (hStrip hz) (ha (mem_image_of_mem _ hz))).1
  · apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hLength.eventually
      (eventually_retainedStageCorrection_shifted_displacement G φ W hRate hε a)] with i hi
    intro z hz
    simpa only [dist_comm] using
      (hi (hNeck i) (C i) z (hStrip hz) (ha (mem_image_of_mem _ hz))).2

private theorem locallyUniformOn_of_compact
    {ι : Type*} {p : Filter ι} {f : ι → Point → Pt} {v : Point → Pt}
    (h : ∀ K : Set Point, IsCompact K → K ⊆ Floer.closedStrip → TendstoUniformlyOn f v p K) :
    TendstoLocallyUniformlyOn f v p Floer.closedStrip := by
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε z hz
  let K := Floer.closedStrip ∩ closedBall z 1
  have hClosed : IsClosed Floer.closedStrip := isClosed_Icc.preimage continuous_snd
  have hCompact : IsCompact K := (isCompact_closedBall z 1).of_isClosed_subset
    (hClosed.inter isClosed_closedBall) inter_subset_right
  have hK : K ∈ 𝓝[Floer.closedStrip] z :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (closedBall_mem_nhds z zero_lt_one))
  exact ⟨K, hK, (Metric.tendstoUniformlyOn_iff.1 (h K hCompact inter_subset_left)) ε hε⟩

/-- Actual native translated strips converge locally uniformly on the
entire closed domain, including both boundary lines. -/
theorem tendstoLocallyUniformlyOn_retainedStageCorrection_shifts
    (W : RetainedFrames G φ hw u v) {M r rate amplitude : ℝ} (hRate : 0 < rate)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (hNeck : ∀ n, W.frames.start ≤ length n)
    (C : ∀ n, RestoredStageCorrectionData (W.restored (length n) (hNeck n)) M r rate amplitude) :
    TendstoLocallyUniformlyOn
      (fun n ↦ stripMap
        ((retainedStageCorrection_nativeStrip G φ W _ (hNeck n) (C n)).longitudinalShift
          (-(length n))).map) (stripMap u.map) atTop Floer.closedStrip ∧
    TendstoLocallyUniformlyOn
      (fun n ↦ stripMap
        ((retainedStageCorrection_nativeStrip G φ W _ (hNeck n) (C n)).longitudinalShift
          (length n)).map) (stripMap v.map) atTop Floer.closedStrip := by
  have hLeft : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (retainedStageCorrection_nativeStrip G φ W _ (hNeck n) (C n)).map
        (z - (length n, 0))) (stripMap u.map) atTop Floer.closedStrip := by
    apply locallyUniformOn_of_compact
    intro K hK hSub
    exact (tendstoUniformlyOn_retainedStageCorrection_shifted W hRate length hLength hNeck C hK hSub).1
  have hRight : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (retainedStageCorrection_nativeStrip G φ W _ (hNeck n) (C n)).map
        (z + (length n, 0))) (stripMap v.map) atTop Floer.closedStrip := by
    apply locallyUniformOn_of_compact
    intro K hK hSub
    exact (tendstoUniformlyOn_retainedStageCorrection_shifted W hRate length hLength hNeck C hK hSub).2
  constructor
  · apply hLeft.congr
    intro n z _hz
    rw [Strip.longitudinalShift_map, stripMap_compactStripShift]
    have hPoint : z - (length n, 0) = (z.1 + -(length n), z.2) := by
      apply Prod.ext <;> simp [sub_eq_add_neg]
    exact congrArg
      (stripMap (retainedStageCorrection_nativeStrip G φ W _ (hNeck n) (C n)).map) hPoint
  · apply hRight.congr
    intro n z _hz
    rw [Strip.longitudinalShift_map, stripMap_compactStripShift]
    have hPoint : z + (length n, 0) = (z.1 + length n, z.2) := by
      apply Prod.ext <;> simp
    exact congrArg
      (stripMap (retainedStageCorrection_nativeStrip G φ W _ (hNeck n) (C n)).map) hPoint

/-- The same original corrected strips converge with all physical
derivatives to both original components on every closed chart window.
The gradient and elliptic estimates are derived from the fixed native
equation; no derivative-convergence premise is supplied. -/
theorem retainedStageCorrection_smooth_shifted_convergence
    (W : RetainedFrames G φ hw u v) {M r rate amplitude : ℝ} (hRate : 0 < rate)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (hNeck : ∀ n, W.frames.start ≤ length n)
    (C : ∀ n, RestoredStageCorrectionData (W.restored (length n) (hNeck n)) M r rate amplitude) :
    (∀ x (K : Set Point), IsCompact K →
      K ⊆ Floer.closedStrip ∩ (stripMap u.map) ⁻¹' (extChartAt Iₛ x).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt Iₛ x ∘ stripMap
          ((retainedStageCorrection_nativeStrip G φ W _ (hNeck n) (C n)).longitudinalShift
            (-(length n))).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt Iₛ x ∘ stripMap u.map) Floer.closedStrip) atTop K) ∧
    (∀ x (K : Set Point), IsCompact K →
      K ⊆ Floer.closedStrip ∩ (stripMap v.map) ⁻¹' (extChartAt Iₛ x).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt Iₛ x ∘ stripMap
          ((retainedStageCorrection_nativeStrip G φ W _ (hNeck n) (C n)).longitudinalShift
            (length n)).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt Iₛ x ∘ stripMap v.map) Floer.closedStrip) atTop K) := by
  obtain ⟨hLeft, hRight⟩ :=
    tendstoLocallyUniformlyOn_retainedStageCorrection_shifts W hRate length hLength hNeck C
  exact ⟨nativeStageStrip_smooth_convergence_of_locallyUniformly G φ _ u hLeft,
    nativeStageStrip_smooth_convergence_of_locallyUniformly G φ _ v hRight⟩

end JainFirst.Pairwise.NativeRestoredStage

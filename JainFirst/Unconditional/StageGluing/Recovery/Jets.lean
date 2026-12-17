module

public import JainFirst.Unconditional.StageGluing.Recovery.Interfaces
public import JainFirst.Pairwise.NativeRestoredStageConvergence
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Floer.CompactStripShift
import all JainFirst.NativeStripShiftMass

/-!
# Action 6 of the recovery lane: physical jets

Codex's convergence theorem `retainedStageCorrection_smooth_shifted_convergence`
(`Pairwise/NativeRestoredStageConvergence.lean:201`) consumes correction packets `RestoredStageCorrectionData`
(`NativeRestoredStageCorrection.lean:66`), whose field `norm_by_offset : ‖x‖ ≤ 2M‖F(0)‖` is not part of
`IsCorrection` and is not derivable from it. Its proof uses only the region membership, the equation and a vanishing
norm. The adapter below reruns that proof for supplied regional zeros (`retainedZero_outer_displacement`,
`retainedZero_smooth_shifted_convergence`); the retained family supplies such zeros with norm at most
`C e^{-κR}` (`tendsto_correction_norm`), which gives action 6 for every family (`physicalJetsAt`), at every stage
(`∅` included), for every `R ≥ A.threshold`. Nothing here uses a class, energy-addition or nonstationarity statement
(no import of `Invariants.lean`; the proof uses only the displacement modulus, the outer formulas of the literal
preglue, the exponential size bound and Codex's C0-to-smooth theorem).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance recoveryJetsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The adapter: supplied regional zeros with vanishing norm -/

section Adapter

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε₀ : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε₀} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes₀ F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {δ : ℝ} {hw : StageWeight G φ P δ}

/-- **Outer displacement for every small regional zero** (no correction packet): for every `ε > 0` a size `η > 0`
such that every regional zero of norm `< η` of every restored preglue of `W` has its native recovery `ε`-close, on the
two outer regions, to the two components translated by the neck length. From
`retainedFrames_uniform_physical_displacement` (`Pairwise/NativeRestoredStageDisplacement.lean:137`) and the outer
formulas of the literal preglue (`(W.restored R hR).construction.physical`). -/
theorem retainedZero_outer_displacement
    (W : RetainedFrames G φ hw u v) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ (R : ℝ) (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0), ‖b‖ < η →
      (∀ z ∈ Floer.closedStrip, z.1 ≤ -1 →
        dist (stripMap (NativeRestoredStage.retainedFrames_nativeStrip G φ W R hR b hb hz).map z)
          (stripMap u.map (z + (R, 0))) < ε) ∧
      (∀ z ∈ Floer.closedStrip, 1 ≤ z.1 →
        dist (stripMap (NativeRestoredStage.retainedFrames_nativeStrip G φ W R hR b hb hz).map z)
          (stripMap v.map (z - (R, 0))) < ε) := by
  obtain ⟨η, hη, hD⟩ := NativeRestoredStage.retainedFrames_uniform_physical_displacement G φ W hε
  refine ⟨η, hη, fun R hR b hb _hz hSmall ↦ ?_⟩
  have hPhysical := (W.restored R hR).construction.physical G φ P
  constructor
  · intro z hzS hLeft
    rw [← hPhysical.2.2.2.2.2.1 z hzS hLeft]
    exact hD R hR b hb hSmall z hzS
  · intro z hzS hRight
    rw [← hPhysical.2.2.2.2.2.2.1 z hzS hRight]
    exact hD R hR b hb hSmall z hzS

private theorem recovery_locallyUniformOn_of_compact {Y : Type*} [PseudoMetricSpace Y]
    {ι : Type*} {p : Filter ι} {f : ι → ℝ × ℝ → Y} {g : ℝ × ℝ → Y}
    (h : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Floer.closedStrip → TendstoUniformlyOn f g p K) :
    TendstoLocallyUniformlyOn f g p Floer.closedStrip := by
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε z hz
  let K := Floer.closedStrip ∩ closedBall z 1
  have hClosed : IsClosed Floer.closedStrip := isClosed_Icc.preimage continuous_snd
  have hCompact : IsCompact K := (isCompact_closedBall z 1).of_isClosed_subset
    (hClosed.inter isClosed_closedBall) inter_subset_right
  have hK : K ∈ 𝓝[Floer.closedStrip] z :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (closedBall_mem_nhds z zero_lt_one))
  exact ⟨K, hK, (Metric.tendstoUniformlyOn_iff.1 (h K hCompact inter_subset_left)) ε hε⟩

/-- **Jets adapter** (Codex's `retainedStageCorrection_smooth_shifted_convergence`,
`NativeRestoredStageConvergence.lean:201`, for supplied regional zeros instead of `RestoredStageCorrectionData`
packets). Along every cofinal sequence of neck lengths, for every sequence of regional zeros of the same retained
restored equations whose norms tend to zero, the two translated native recoveries converge to the two original
components in every physical chart derivative, uniformly on compact closed-strip windows (both boundary lines
included), along the whole sequence. The last step is `nativeStageStrip_smooth_convergence_of_locallyUniformly`
(`Floer/NativeStripC0SmoothStage.lean:77`). -/
theorem retainedZero_smooth_shifted_convergence
    (W : RetainedFrames G φ hw u v)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (hNeck : ∀ n, W.frames.start ≤ length n)
    (x : ∀ n, StripW1p δ (W.restored (length n) (hNeck n)).nativeChart.planes 4)
    (hx : ∀ n, x n ∈ (W.restored (length n) (hNeck n)).nativeChart.region)
    (hz : ∀ n, (W.restored (length n) (hNeck n)).nativeChart.sectionMap (x n) = 0)
    (hSmall : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0)) :
    (∀ y (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ Floer.closedStrip ∩ (stripMap u.map) ⁻¹' (extChartAt (sphereProductModel (Dart E)) y).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap
          ((NativeRestoredStage.retainedFrames_nativeStrip G φ W _ (hNeck n) (x n) (hx n) (hz n)).longitudinalShift
            (-(length n))).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap u.map)
          Floer.closedStrip) atTop K) ∧
    (∀ y (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ Floer.closedStrip ∩ (stripMap v.map) ⁻¹' (extChartAt (sphereProductModel (Dart E)) y).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap
          ((NativeRestoredStage.retainedFrames_nativeStrip G φ W _ (hNeck n) (x n) (hx n) (hz n)).longitudinalShift
            (length n)).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap v.map)
          Floer.closedStrip) atTop K) := by
  -- the shifted displacement on a compact window
  have hWindow : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Floer.closedStrip → ∀ ε > (0 : ℝ),
      ∀ᶠ n in atTop, ∀ z ∈ K,
        dist (stripMap u.map z) (stripMap (NativeRestoredStage.retainedFrames_nativeStrip G φ W _ (hNeck n)
          (x n) (hx n) (hz n)).map (z - (length n, 0))) < ε ∧
        dist (stripMap v.map z) (stripMap (NativeRestoredStage.retainedFrames_nativeStrip G φ W _ (hNeck n)
          (x n) (hx n) (hz n)).map (z + (length n, 0))) < ε := by
    intro K hK hStrip ε hε
    obtain ⟨a, ha⟩ := hK.bddAbove_image
      (show ContinuousOn (fun z : ℝ × ℝ ↦ |z.1|) K from continuous_fst.abs.continuousOn)
    obtain ⟨η, hη, hOuter⟩ := retainedZero_outer_displacement G φ W hε
    filter_upwards [hSmall.eventually (gt_mem_nhds hη), hLength.eventually (eventually_ge_atTop (a + 1))]
      with n hn hLen z hzK
    have hz' := hStrip hzK
    have hza := ha (mem_image_of_mem _ hzK)
    have hL : z - (length n, 0) ∈ Floer.closedStrip := by simpa [Floer.closedStrip] using hz'
    have hR' : z + (length n, 0) ∈ Floer.closedStrip := by simpa [Floer.closedStrip] using hz'
    have hsL : (z - (length n, 0)).1 ≤ -1 := by
      change z.1 - length n ≤ -1
      linarith [(abs_le.1 hza).2]
    have hsR : 1 ≤ (z + (length n, 0)).1 := by
      change 1 ≤ z.1 + length n
      linarith [(abs_le.1 hza).1]
    have hO := hOuter (length n) (hNeck n) (x n) (hx n) (hz n) hn
    constructor
    · rw [dist_comm]
      simpa only [sub_add_cancel] using hO.1 _ hL hsL
    · rw [dist_comm]
      simpa only [add_sub_cancel_right] using hO.2 _ hR' hsR
  have hLeft : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (NativeRestoredStage.retainedFrames_nativeStrip G φ W _ (hNeck n) (x n) (hx n)
        (hz n)).map (z - (length n, 0))) (stripMap u.map) atTop Floer.closedStrip :=
    recovery_locallyUniformOn_of_compact fun K hK hSub ↦ Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (hWindow K hK hSub ε hε).mono fun _ h z hzK ↦ (h z hzK).1
  have hRight : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (NativeRestoredStage.retainedFrames_nativeStrip G φ W _ (hNeck n) (x n) (hx n)
        (hz n)).map (z + (length n, 0))) (stripMap v.map) atTop Floer.closedStrip :=
    recovery_locallyUniformOn_of_compact fun K hK hSub ↦ Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦
      (hWindow K hK hSub ε hε).mono fun _ h z hzK ↦ (h z hzK).2
  have hLeft' : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap ((NativeRestoredStage.retainedFrames_nativeStrip G φ W _ (hNeck n) (x n) (hx n)
        (hz n)).longitudinalShift (-(length n))).map) (stripMap u.map) atTop Floer.closedStrip := by
    apply hLeft.congr
    intro n z _hz
    rw [Strip.longitudinalShift_map, stripMap_compactStripShift]
    have hPoint : z - (length n, 0) = (z.1 + -(length n), z.2) := by
      apply Prod.ext <;> simp [sub_eq_add_neg]
    exact congrArg (stripMap (NativeRestoredStage.retainedFrames_nativeStrip G φ W _ (hNeck n) (x n) (hx n)
      (hz n)).map) hPoint
  have hRight' : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap ((NativeRestoredStage.retainedFrames_nativeStrip G φ W _ (hNeck n) (x n) (hx n)
        (hz n)).longitudinalShift (length n)).map) (stripMap v.map) atTop Floer.closedStrip := by
    apply hRight.congr
    intro n z _hz
    rw [Strip.longitudinalShift_map, stripMap_compactStripShift]
    have hPoint : z + (length n, 0) = (z.1 + length n, z.2) := by
      apply Prod.ext <;> simp
    exact congrArg (stripMap (NativeRestoredStage.retainedFrames_nativeStrip G φ W _ (hNeck n) (x n) (hx n)
      (hz n)).map) hPoint
  exact ⟨nativeStageStrip_smooth_convergence_of_locallyUniformly G φ _ u hLeft',
    nativeStageStrip_smooth_convergence_of_locallyUniformly G φ _ v hRight'⟩

end Adapter

namespace AllStageCorrectionFamily

/-- The retained zeros tend to zero in their weighted norms along every cofinal sequence of neck lengths. -/
theorem tendsto_correction_norm {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg)
    (b : AllStageBrokenConfigurations G φ P) (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (hNeck : ∀ n, A.threshold ≤ length n) :
    Tendsto (fun n ↦ ‖A.correction b (length n) (hNeck n)‖) atTop (𝓝 0) := by
  have hExp₀ : Tendsto (fun R : ℝ ↦ Real.exp (-(A.rate * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop A.rate_pos)
  have hExp : Tendsto (fun R : ℝ ↦ A.constant * Real.exp (-(A.rate * R))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hExp₀.const_mul A.constant
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ A.correction_norm_le b (length n) (hNeck n))
    (hExp.comp hLength)

/-- **Action 6 on every family** (`gluing-convergence--proper-stage-physical-jets`). -/
theorem physicalJetsAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : PhysicalJetsAt A :=
  fun b length hLength hNeck ↦
    retainedZero_smooth_shifted_convergence G φ (retainedFrames G φ hw b.left.val b.right.val) length hLength
      (fun n ↦ (A.frames_start_le b).trans (hNeck n))
      (fun n ↦ A.correction b (length n) (hNeck n))
      (fun n ↦ A.correction_mem_region b (length n) (hNeck n))
      (fun n ↦ A.sectionMap_correction b (length n) (hNeck n))
      (A.tendsto_correction_norm b length hLength hNeck)

end AllStageCorrectionFamily

end JainFirst.Unconditional.StageGluing.Recovery

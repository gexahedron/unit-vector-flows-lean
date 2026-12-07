module

public import JainFirst.Pairwise.NativeOrdinaryTranslationAlignment
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlicesPhysical
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube

/-!
# Compact-open convergence at the original ordinary component positions

The literal recovered maps of any supplied ordinary correction family,
shifted by the original two neck positions, approach the original two
components in the physical compact-open topology. Uniform control of the
entire two exterior regions gives this for every cofinal filter, without
choosing a subsequence or changing a correction, frame, weight or chord.

Physical maps clamp their transverse argument to the closed strip, so the
conclusion applies to the actual physical phase domains on all of `ℝ × ℝ`.
The empty stage is included: the proof uses the all-stage restored preglue
estimates and never appeals to a proper-stage selected section.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames)
open TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

private theorem physicalMap_clamped_shift {X : Type} [TopologicalSpace X]
    (m : C(Square, X)) (z : Point) (a : ℝ) :
    stripMap m ((closedStripValuePoint z).val - (a, 0)) =
      stripMap m (z - (a, 0)) := by
  change m (stripParameter (z.1 - a), chordParameter ((chordParameter z.2 : ℝ) - 0)) =
    m (stripParameter (z.1 - a), chordParameter (z.2 - 0))
  simp only [sub_zero]
  congr 2
  exact projIcc_of_mem zero_le_one (chordParameter z.2).property

private theorem physicalMap_clamped {X : Type} [TopologicalSpace X]
    (m : C(Square, X)) (z : Point) :
    stripMap m (closedStripValuePoint z).val = stripMap m z := by
  simpa only [Prod.mk_zero_zero, sub_zero] using physicalMap_clamped_shift m z 0

namespace PairCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {δ : ℝ} {hw : StageWeight G φ P δ} {W : RetainedFrames G φ hw u v}
  (C : PairCorrectionFamily W)

/-- Compact-open convergence of the two physical component readouts along
every cofinal filter of necks. These are precisely the maps recovered from
the supplied correction family, including at the empty stage. -/
theorem tendsto_shifted_native_physicalMaps
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, C.threshold ≤ length i) :
    Tendsto (fun i ↦ shiftedPhysicalMap (length i) (C.nativeStrip (length i) (hNeck i)).map) p
      (𝓝 (shiftedPhysicalMap 0 u.map)) ∧
    Tendsto (fun i ↦ shiftedPhysicalMap (-(length i)) (C.nativeStrip (length i) (hNeck i)).map) p
      (𝓝 (shiftedPhysicalMap 0 v.map)) := by
  have hWindow (S : Set Point) (hS : IsCompact S) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in p, ∀ z ∈ S,
        dist (shiftedPhysicalMap (length i) (C.nativeStrip (length i) (hNeck i)).map z)
          (shiftedPhysicalMap 0 u.map z) < ε ∧
        dist (shiftedPhysicalMap (-(length i)) (C.nativeStrip (length i) (hNeck i)).map z)
          (shiftedPhysicalMap 0 v.map z) < ε := by
    obtain ⟨a, ha⟩ := hS.bddAbove_image
      (show ContinuousOn (fun z : Point ↦ |z.1|) S from continuous_fst.abs.continuousOn)
    filter_upwards [hLength.eventually (C.eventually_native_outer_displacement hε),
      hLength.eventually (eventually_ge_atTop (a + 1))] with i hOuter hLen z hz
    have hza := ha (mem_image_of_mem _ hz)
    have hStrip := (closedStripValuePoint z).property
    have hLeftPoint : (closedStripValuePoint z).val - (length i, 0) ∈ Floer.closedStrip := by
      simpa only [Floer.closedStrip, mem_ofPred_eq, Prod.snd_sub, sub_zero] using hStrip
    have hRightPoint : (closedStripValuePoint z).val + (length i, 0) ∈ Floer.closedStrip := by
      simpa only [Floer.closedStrip, mem_ofPred_eq, Prod.snd_add, add_zero] using hStrip
    have hLeftPos : ((closedStripValuePoint z).val - (length i, 0)).1 ≤ -1 := by
      change z.1 - length i ≤ -1
      linarith [(abs_le.1 hza).2]
    have hRightPos : 1 ≤ ((closedStripValuePoint z).val + (length i, 0)).1 := by
      change 1 ≤ z.1 + length i
      linarith [(abs_le.1 hza).1]
    have hLeft := (hOuter (hNeck i)).1 _ hLeftPoint hLeftPos
    have hRight := (hOuter (hNeck i)).2 _ hRightPoint hRightPos
    rw [sub_add_cancel] at hLeft
    rw [add_sub_cancel_right] at hRight
    constructor
    · change dist (stripMap (C.nativeStrip (length i) (hNeck i)).map (z - (length i, 0)))
        (stripMap u.map (z - (0, 0))) < ε
      simpa only [physicalMap_clamped_shift, physicalMap_clamped, Prod.mk_zero_zero, sub_zero] using hLeft
    · have hPlus : (length i, 0) = -((-(length i), 0) : Point) := by ext <;> simp
      rw [hPlus, ← sub_eq_add_neg] at hRight
      change dist (stripMap (C.nativeStrip (length i) (hNeck i)).map (z - (-(length i), 0)))
        (stripMap v.map (z - (0, 0))) < ε
      simpa only [physicalMap_clamped_shift, physicalMap_clamped, Prod.mk_zero_zero, sub_zero] using hRight
  constructor
  · apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro S hS
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hWindow S hS ε hε] with i hi
    intro z hz
    simpa only [dist_comm] using (hi z hz).1
  · apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro S hS
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [hWindow S hS ε hε] with i hi
    intro z hz
    simpa only [dist_comm] using (hi z hz).2

/-- The two original physical phase neighbourhoods contain every sufficiently
long recovery, with the original component positions and the same family. -/
theorem eventually_native_physical_neighbourhoods
    {UL UR : Set C(Point, Dart E → UnitSphere)}
    (hUL : IsOpen UL) (hLeft : shiftedPhysicalMap 0 u.map ∈ UL)
    (hUR : IsOpen UR) (hRight : shiftedPhysicalMap 0 v.map ∈ UR) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : C.threshold ≤ R,
      shiftedPhysicalMap R (C.nativeStrip R hR).map ∈ UL ∧
        shiftedPhysicalMap (-R) (C.nativeStrip R hR).map ∈ UR := by
  let Z := Ici C.threshold
  let length : Z → ℝ := Subtype.val
  let p : Filter Z := Filter.comap length atTop
  have hLength : Tendsto length p atTop := tendsto_comap
  have hConv := C.tendsto_shifted_native_physicalMaps length hLength (fun z ↦ z.property)
  have hBoth : ∀ᶠ z : Z in p,
      shiftedPhysicalMap z.val (C.nativeStrip z.val z.property).map ∈ UL ∧
        shiftedPhysicalMap (-z.val) (C.nativeStrip z.val z.property).map ∈ UR :=
    (hConv.1.eventually (hUL.mem_nhds hLeft)).and
      (hConv.2.eventually (hUR.mem_nhds hRight))
  obtain ⟨S, hS, hSub⟩ := Filter.mem_comap.1 hBoth
  filter_upwards [hS] with R hR
  intro hThreshold
  exact hSub (show length (⟨R, hThreshold⟩ : Z) ∈ S from hR)

end PairCorrectionFamily

end JainFirst.Unconditional.StageGluing.Recovery

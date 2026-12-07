module

public import JainFirst.Native.NativeDiscFacePreglueMap
public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
import all JainFirst.Native.NativeDiscFacePreglueMap
import all JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
import JainFirst.StripEndConvergence

/-!
# The actual compactified map of a marked-disc insertion

The explicit insertion is constant outside its fixed source neighbourhood in
the frame anchored at the attached boundary. It therefore extends to the
original compactified strip. Applying the same original Hamiltonian flow
gives the full original chord on both ends and the original two boundary
labels. The selected continuous map below is certified to equal the explicit
physical insertion at every finite strip point.

The compactification proof follows the native-square construction in
`Floer/V4/PairExistence/ChordFlowPregluing.lean`. Here its two asymptotic limits
are proved from exact compact support, rather than from two strip ends.
No Floer equation, correction, class identity or full-building convergence is
asserted for this trial map.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeDiscFacePreglue

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The marked-disc insertion has the original attaching point as its exact
uniform negative-end limit. -/
theorem markedDiscMap_tendsto_atBot (d : AttachedDisc x upper) (node ε : ℝ) :
    TendstoUniformlyOn (fun s t ↦ markedDiscMap d node ε (s, t))
      (fun _ ↦ x.val (sideEndpoint upper)) atBot (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  filter_upwards [eventually_le_atBot (node - 1 / 4)] with s hs t _
  have hfar : 1 / 4 ≤ |(s, t).1 - node| := by
    dsimp
    rw [abs_of_nonpos (by linarith : s - node ≤ 0)]
    linarith
  rw [markedDiscMap_eq_node_of_far d node ε hfar, dist_self]
  exact hη

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- The same attaching point is the exact uniform positive-end limit. -/
theorem markedDiscMap_tendsto_atTop (d : AttachedDisc x upper) (node ε : ℝ) :
    TendstoUniformlyOn (fun s t ↦ markedDiscMap d node ε (s, t))
      (fun _ ↦ x.val (sideEndpoint upper)) atTop (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  filter_upwards [eventually_ge_atTop (node + 1 / 4)] with s hs t _
  have hfar : 1 / 4 ≤ |(s, t).1 - node| := by
    dsimp
    rw [abs_of_nonneg (by linarith : 0 ≤ s - node)]
    linarith
  rw [markedDiscMap_eq_node_of_far d node ε hfar, dist_self]
  exact hη

/-- The explicit physical insertion extends to the original native square,
with its same full chord on both end edges and its two original branes. -/
theorem exists_compactifiedMap (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : C(ChordInterval × ChordInterval, M),
      EqOn (stripMap m) (physicalMap d node ε) closedStrip ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap m) closedStrip ∧
      (∀ t : ChordInterval, m (chordStart, t) = x.val t) ∧
      (∀ t : ChordInterval, m (chordFinish, t) = x.val t) ∧
      (∀ s : ChordInterval, m (s, chordStart) ∈ L₀) ∧
      (∀ s : ChordInterval, m (s, chordFinish) ∈ L₁) := by
  have hcont : ContinuousOn (markedDiscMap d node ε) (univ ×ˢ Icc (0 : ℝ) 1) :=
    (markedDiscMap_smooth d node hε).continuousOn.mono (fun _ hp ↦ hp.2)
  obtain ⟨F, hF, hMinus, hPlus⟩ := exists_continuous_stripCompactification hcont
    (markedDiscMap_tendsto_atBot d node ε) (markedDiscMap_tendsto_atTop d node ε)
  let q (a : ChordInterval × ChordInterval) : M := F (stripEndHomeomorph.symm a.1, a.2)
  have hq : Continuous q := F.continuous.comp
    ((stripEndHomeomorph.symm.continuous.comp continuous_fst).prodMk continuous_snd)
  let m : C(ChordInterval × ChordInterval, M) :=
    ⟨fun a ↦ chordFlow A (sideTime upper) a.2.val (q a),
      (chordFlow_contMDiff A hω).continuous.comp
        ((continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk hq)⟩
  have hFinite (s : ℝ) : stripEndHomeomorph.symm (stripParameter s) = (s : EReal) :=
    stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe s).symm
  have hBot : stripEndHomeomorph.symm chordStart = ⊥ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm
  have hTop : stripEndHomeomorph.symm chordFinish = ⊤ :=
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm
  have hRead (s : ℝ) (t : ChordInterval) :
      m (stripParameter s, t) = physicalMap d node ε (s, t.val) := by
    change chordFlow A (sideTime upper) t.val
      (F (stripEndHomeomorph.symm (stripParameter s), t)) =
        chordFlow A (sideTime upper) t.val (markedDiscMap d node ε (s, t.val))
    rw [hFinite, hF]
  have hEq : EqOn (stripMap m) (physicalMap d node ε) closedStrip := by
    intro p hp
    simpa only [stripMap, projIcc_of_mem zero_le_one hp] using
      hRead p.1 (⟨p.2, hp⟩ : ChordInterval)
  have hM (t : ChordInterval) : m (chordStart, t) = x.val t := by
    change chordFlow A (sideTime upper) t.val
      (F (stripEndHomeomorph.symm chordStart, t)) = _
    rw [hBot, hMinus]
    exact chordFlow_from_side A hω x upper t
  have hP (t : ChordInterval) : m (chordFinish, t) = x.val t := by
    change chordFlow A (sideTime upper) t.val
      (F (stripEndHomeomorph.symm chordFinish, t)) = _
    rw [hTop, hPlus]
    exact chordFlow_from_side A hω x upper t
  refine ⟨m, hEq, (physicalMap_smooth hω d node hε).congr hEq, hM, hP, ?_, ?_⟩
  · intro s
    rw [← stripEndHomeomorph.apply_symm_apply s]
    generalize stripEndHomeomorph.symm s = a
    induction a using EReal.rec with
    | bot => rw [stripEndHomeomorph_bot, hM]; exact x.property.1
    | top => rw [stripEndHomeomorph_top, hP]; exact x.property.1
    | coe s =>
        rw [stripEndHomeomorph_coe, hRead]
        exact (physicalMap_boundary hω d node s hε).1
  · intro s
    rw [← stripEndHomeomorph.apply_symm_apply s]
    generalize stripEndHomeomorph.symm s = a
    induction a using EReal.rec with
    | bot => rw [stripEndHomeomorph_bot, hM]; exact x.property.2.1
    | top => rw [stripEndHomeomorph_top, hP]; exact x.property.2.1
    | coe s =>
        rw [stripEndHomeomorph_coe, hRead]
        exact (physicalMap_boundary hω d node s hε).2

/-- One certified compactification of the same original physical insertion.
All subsequent readouts refer to this single continuous map. -/
def compactifiedMap (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) : C(ChordInterval × ChordInterval, M) :=
  (exists_compactifiedMap hω d node hε).choose

/-- Exact readback at every finite point of the original closed strip. -/
theorem compactifiedMap_stripMap (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    EqOn (stripMap (compactifiedMap hω d node hε)) (physicalMap d node ε) closedStrip :=
  (exists_compactifiedMap hω d node hε).choose_spec.1

/-- Smoothness up to both physical boundary traces. -/
theorem compactifiedMap_smooth (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap (compactifiedMap hω d node hε)) closedStrip :=
  (exists_compactifiedMap hω d node hε).choose_spec.2.1

/-- The entire original chord on the negative end. -/
theorem compactifiedMap_atOutput (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ChordInterval) :
    compactifiedMap hω d node hε (chordStart, t) = x.val t :=
  (exists_compactifiedMap hω d node hε).choose_spec.2.2.1 t

/-- The entire same original chord on the positive end. -/
theorem compactifiedMap_atInput (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ChordInterval) :
    compactifiedMap hω d node hε (chordFinish, t) = x.val t :=
  (exists_compactifiedMap hω d node hε).choose_spec.2.2.2.1 t

/-- The original lower boundary label, including both corners. -/
theorem compactifiedMap_atLower (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ChordInterval) :
    compactifiedMap hω d node hε (s, chordStart) ∈ L₀ :=
  (exists_compactifiedMap hω d node hε).choose_spec.2.2.2.2.1 s

/-- The original upper boundary label, including both corners. -/
theorem compactifiedMap_atUpper (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ChordInterval) :
    compactifiedMap hω d node hε (s, chordFinish) ∈ L₁ :=
  (exists_compactifiedMap hω d node hε).choose_spec.2.2.2.2.2 s

end JainFirst.NativeDiscFacePreglue

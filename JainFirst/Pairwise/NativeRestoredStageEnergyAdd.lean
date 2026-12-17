module

public import JainFirst.Pairwise.NativeRestoredStageClass
public import JainFirst.Pairwise.MixedStageSelectedEnergyDegree
public import JainFirst.Pairwise.HamiltonianImageStripCarriers
public import JainFirst.StripCompactnessHamiltonianEnergy
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.MixedStageSelectedEnergyDegree
import all JainFirst.Pairwise.HamiltonianImageStripCarriers
import all JainFirst.Pairwise.HamiltonianImageStripMaps
import all JainFirst.Floer.StripClassConcatenation
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Exact original energy addition for restored proper-stage zeros

The actual constructed relative homotopy to the sewn square is transported
by the original Hamiltonian flow. In the final frame the original native
area functional evaluates each physical strip, and the matching Hamiltonian
end contributions cancel. Thus every supplied original restored zero at a
sufficiently long neck has exactly the sum of the two component energies.
No energy equality, class sum, native recovery or convergence is a premise.
If either original component is nonstationary, the same native correction
is nonstationary and hence determines a genuine native quotient point.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight
open GraphCoefficients.SelectedEnergyDegree

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => Dt → UnitSphere
local notation "Iₛ" => sphereProductModel Dt
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "σ" => sphereProductForm Dt
local notation "hω" => sphereProductForm_isSymplectic Dt
local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input middle output : mixedStageChord G A stage}

private theorem stageStrip_energy_eq_zero_of_not_nonstationary
    {i o : mixedStageChord G A stage} (w : Strip A i o)
    (hw : ¬w.Nonstationary) : w.energy = 0 := by
  have hMap : w.map = (chordStationaryStrip A i).map := by
    apply compactStripMap_ext
    intro s t
    have h := w.stripMap_eq_chord_of_not_nonstationary hw false (s, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change w.map (stripParameter s, chordParameter (t : ℝ)) =
      i.val (chordParameter (t : ℝ)) at h
    change w.map (stripParameter s, t) = i.val t
    simpa only [ht] using h
  unfold Strip.energy
  rw [hMap]
  exact chordStationaryStrip_energy A i

/-- Transport the actual full-chord sewn-square homotopy by the original
time-dependent Hamiltonian flow. No independent final-frame class is used. -/
theorem finalFrame_class_add_of_reparam_homotopy
    (g : Strip A input output) (u : Strip A middle output) (v : Strip A input middle)
    (q : C(CI, CI)) (hq₀ : q 0 = 0) (hq₁ : q 1 = 1)
    (H : (g.map.comp (squareLengthReparam q)).Homotopy (u.concatenationMap v))
    (hL : ∀ τ s, H (τ, (s, 0)) ∈ G.vertexConstraint)
    (hU : ∀ τ s, H (τ, (s, 1)) ∈ edgeStage stage)
    (hO : ∀ τ t, H (τ, (0, t)) = output.val t)
    (hI : ∀ τ t, H (τ, (1, t)) = input.val t) :
    (chordFinalFrameStrip hω g).polygonClass =
      (chordFinalFrameStrip hω u).polygonClass +
        (chordFinalFrameStrip hω v).polygonClass := by
  let T : ((chordFinalFrameStrip hω g).map.comp (squareLengthReparam q)).Homotopy
      ((chordFinalFrameStrip hω u).concatenationMap (chordFinalFrameStrip hω v)) := {
    toFun p := chordFlow A p.2.2.val 1 (H p)
    continuous_toFun := (chordFlow_contMDiff A (hω).isNondegenerate).continuous.comp
      (((continuous_subtype_val.comp continuous_snd.snd).prodMk continuous_const).prodMk
        H.continuous)
    map_zero_left z := by
      change chordFlow A z.2.val 1 (H (0, z)) = _
      exact congrArg (chordFlow A z.2.val 1) (H.map_zero_left z)
    map_one_left z := by
      change chordFlow A z.2.val 1 (H (1, z)) = _
      refine (congrArg (chordFlow A z.2.val 1) (H.map_one_left z)).trans ?_
      change chordFlow A z.2.val 1 (((u.compactifiedPath).trans (v.compactifiedPath)) z.1 z.2) =
        ((((chordFinalFrameStrip hω u).compactifiedPath).trans
          ((chordFinalFrameStrip hω v).compactifiedPath)) z.1) z.2
      simp only [Path.trans_apply]
      split_ifs <;> rfl }
  apply (chordFinalFrameStrip hω g).polygonClass_eq_concatenation_of_reparam_homotopy
    (chordFinalFrameStrip hω u) (chordFinalFrameStrip hω v) q hq₀ hq₁ T
  · intro τ s
    exact ⟨H (τ, (s, 0)), hL τ s, rfl⟩
  · intro τ s
    change chordFlow A 1 1 (H (τ, (s, 1))) ∈ edgeStage stage
    rw [chordFlow_self]
    exact hU τ s
  · intro τ t
    change chordFlow A t.val 1 (H (τ, (0, t))) = _
    rw [hO]
    have h := (chordFinalFrameStrip hω u).atOutput t
    change chordFlow A t.val 1 (u.map (chordStart, t)) = _ at h
    rw [u.atOutput] at h
    exact h
  · intro τ t
    change chordFlow A t.val 1 (H (τ, (1, t))) = _
    rw [hI]
    have h := (chordFinalFrameStrip hω v).atInput t
    change chordFlow A t.val 1 (v.map (chordFinish, t)) = _ at h
    rw [v.atInput] at h
    exact h

/-- The retained original full-stage physical strip is evaluated by its
actual final-frame area functional, including its original endpoint terms. -/
theorem finalFrame_nativeClass_area
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      A (hω).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0))
    {i o : mixedStageChord G A stage} (w : Strip A i o) :
    selectedNativeArea G φ A stage
      (nativeClassUnrelabel (chordFinalLower A G.vertexConstraint) (edgeStage stage)
        (chordFinalFrameStrip hω w).polygonClass) =
      w.energy - ((chordFinalFrameChord A hω i).hamiltonianIntegral -
        (chordFinalFrameChord A hω o).hamiltonianIntegral) := by
  let L₀ := chordFinalLower A G.vertexConstraint
  let L₁ := edgeStage stage
  let (j : Fin 2) :
      ChartedSpace (mixedStageLabelBrane G φ (selectedNativeIndex stage j)).chartSpace
        (nativeTwoLabels L₀ L₁ j) := selectedNativeCharts G φ A stage j
  let (j : Fin 2) : IsManifold (selectedNativeModel G φ stage j) ∞
      (nativeTwoLabels L₀ L₁ j) := selectedNative_isManifold G φ A stage j
  let (j : Fin 2) : SigmaCompactSpace (nativeTwoLabels L₀ L₁ j) :=
    selectedNative_sigmaCompactSpace G φ A stage j
  obtain ⟨ψm, Qm, hxm, hzm, _, _, _, hm₀, hm₁, hfm, _⟩ :=
    mixedStageFinalFrame_endCharts_of_nondegenerate G φ hnd o
  obtain ⟨ψp, Qp, hxp, hzp, _, _, _, hp₀, hp₁, hfp, _⟩ :=
    mixedStageFinalFrame_endCharts_of_nondegenerate G φ hnd i
  have h := (chordFinalFrameStrip hω w).areaEvaluationFamily_nativeClass_eq_energy_sub_hamiltonian
    (I := Iₛ) (M := Pt)
    (F := fun j : Fin 2 => (mixedStageLabelBrane G φ (selectedNativeIndex stage j)).modelSpace)
    (H' := fun j : Fin 2 => (mixedStageLabelBrane G φ (selectedNativeIndex stage j)).chartSpace)
    (I' := selectedNativeModel G φ stage)
    (hω).isNondegenerate ((SmoothForm.isClosed_def _).mp (hω).isClosed)
    (selectedNative_isSmoothEmbedding G φ A stage) (selectedNative_form_zero G φ A stage)
    ψm ψp hxm hxp hzm hzp (chordFinalFrameChord_apply A hω o)
    (chordFinalFrameChord_apply A hω i) hm₀ hm₁ hp₀ hp₁ hfm hfp
  simpa only [selectedNativeArea, selectedNativeLabels, chordFinalFrameStrip_energy] using h

/-- The actual final-frame class sum forces exact physical energy addition;
the full matching-chord contributions cancel with their original signs. -/
theorem energy_add_of_finalFrame_class
    (hnd : NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      A (hω).isNondegenerate (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0))
    (g : Strip A input output) (u : Strip A middle output) (v : Strip A input middle)
    (hClass : (chordFinalFrameStrip hω g).polygonClass =
      (chordFinalFrameStrip hω u).polygonClass + (chordFinalFrameStrip hω v).polygonClass) :
    g.energy = u.energy + v.energy := by
  have hg := finalFrame_nativeClass_area G φ hnd g
  have hu := finalFrame_nativeClass_area G φ hnd u
  have hv := finalFrame_nativeClass_area G φ hnd v
  rw [hClass, map_add, map_add, hu, hv] at hg
  linarith

section Retained

variable {axes₀ : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes₀ F aL) {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)

/-- Exact original physical energy addition for every original restored
proper-stage zero at a sufficiently long neck, before any choice of zero. -/
theorem eventually_restoredPreglue_nativeStrip_energy_add
    (hs : stage ≠ ∅) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (B : RestoredPreglue G φ P u v R δ)
      (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
      (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
      (hz : B.nativeChart.sectionMap b = 0),
      (restoredPreglue_nativeStrip G φ B hδ hH b hb hz).energy = u.energy + v.energy := by
  have hHeight := heightStage_of_chord G φ P hs middle
  have hnd := mixedStageCompatibleCore_nondegenerate G φ axes₀ (P.height stage hHeight) stage
    (genericHeightAxes_nondegenerate G φ P.axes_generic stage)
  filter_upwards [eventually_restoredPreglue_region_relative_concatenation G φ P u v hs hδ.le]
    with R hR B hH b hb hz
  obtain ⟨q, hq₀, hq₁, H, hL, hU, hO, hI⟩ := hR B b hb
  exact energy_add_of_finalFrame_class G φ hnd
    (restoredPreglue_nativeStrip G φ B hδ hH b hb hz) u v
    (finalFrame_class_add_of_reparam_homotopy G
      (restoredPreglue_nativeStrip G φ B hδ hH b hb hz) u v q hq₀ hq₁ H hL hU hO hI)

/-- The same original retained uniformly framed correction family has
eventual exact physical energy addition, without choosing a new family. -/
theorem eventually_retainedFrames_nativeStrip_energy_add
    (hs : stage ≠ ∅) {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0),
      (retainedFrames_nativeStrip G φ W R hR b hb hz).energy = u.energy + v.energy := by
  filter_upwards [eventually_restoredPreglue_nativeStrip_energy_add G φ P u v hs hw.1]
    with R hR hNeck b hb hz
  exact hR (W.restored R hNeck) (by
    rw [(W.restored_framed R hNeck).1]
    exact W.hamiltonian_eq) b hb hz

/-- Positive energy of either original component makes every supplied
proper-stage native correction nonstationary at sufficiently long necks.
This gives its genuine native translation class without a new physical
convergence premise. -/
theorem eventually_restoredPreglue_nativeStrip_nonstationary
    (hs : stage ≠ ∅) {δ : ℝ} (hδ : 0 < δ)
    (hMoving : u.Nonstationary ∨ v.Nonstationary) :
    ∀ᶠ R : ℝ in atTop, ∀ (B : RestoredPreglue G φ P u v R δ)
      (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
      (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
      (hz : B.nativeChart.sectionMap b = 0),
      (restoredPreglue_nativeStrip G φ B hδ hH b hb hz).Nonstationary := by
  have hPositive : 0 < u.energy + v.energy := by
    rcases hMoving with hu | hv
    · exact add_pos_of_pos_of_nonneg (u.energy_pos_of_nonstationary_hamiltonian hu) v.energy_nonneg
    · exact add_pos_of_nonneg_of_pos u.energy_nonneg (v.energy_pos_of_nonstationary_hamiltonian hv)
  filter_upwards [eventually_restoredPreglue_nativeStrip_energy_add G φ P u v hs hδ]
    with R hR B hH b hb hz
  by_contra hn
  have hZero := stageStrip_energy_eq_zero_of_not_nonstationary G
    (restoredPreglue_nativeStrip G φ B hδ hH b hb hz) hn
  rw [hR B hH b hb hz] at hZero
  exact hPositive.ne' hZero

/-- Every supplied zero of the unchanged retained proper-stage family
gives a nonstationary native strip when either original component moves. -/
theorem eventually_retainedFrames_nativeStrip_nonstationary
    (hs : stage ≠ ∅) {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v)
    (hMoving : u.Nonstationary ∨ v.Nonstationary) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0),
      (retainedFrames_nativeStrip G φ W R hR b hb hz).Nonstationary := by
  filter_upwards [eventually_restoredPreglue_nativeStrip_nonstationary G φ P u v hs hw.1 hMoving]
    with R hR hNeck b hb hz
  exact hR (W.restored R hNeck) (by
    rw [(W.restored_framed R hNeck).1]
    exact W.hamiltonian_eq) b hb hz

/-- Along every cofinal family of supplied original proper-stage zeros,
the total physical energies converge to the sum of the two original
energies. No physical convergence or independent recovery is assumed. -/
theorem tendsto_retainedFrames_nativeStrip_energy
    (hs : stage ≠ ∅) {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, W.frames.start ≤ length i)
    (b : ∀ i, StripW1p δ (W.restored (length i) (hNeck i)).nativeChart.planes 4)
    (hb : ∀ i, b i ∈ (W.restored (length i) (hNeck i)).nativeChart.region)
    (hz : ∀ i, (W.restored (length i) (hNeck i)).nativeChart.sectionMap (b i) = 0) :
    Tendsto (fun i ↦
      (retainedFrames_nativeStrip G φ W (length i) (hNeck i) (b i) (hb i) (hz i)).energy)
      p (𝓝 (u.energy + v.energy)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hLength.eventually
    (eventually_retainedFrames_nativeStrip_energy_add G φ P u v hs W)] with i hi
  exact (hi (hNeck i) (b i) (hb i) (hz i)).symm

end Retained

end JainFirst.Pairwise.NativeRestoredStage

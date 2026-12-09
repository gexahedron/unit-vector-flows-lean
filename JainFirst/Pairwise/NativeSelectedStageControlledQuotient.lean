module

public import JainFirst.Pairwise.NativeSelectedStageActualPhase
public import JainFirst.Pairwise.NativeSelectedStageActualWeightedInverse
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
public import JainFirst.Native.StripLocalPhaseQuotient
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.StripTopologyCore
import Mathlib.Topology.ContinuousMap.Compact

/-! The quotient chart may use a prescribed normalized physical phase,
and may retain extra control on the native representatives. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageQuotient

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedTranslation
open JainFirst.Pairwise.NativeSelectedStageInverse

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "Square" => ChordInterval × ChordInterval
local notation "Maps" => C(Square, Pt)
local notation "σ" => sphereProductForm D

local instance nativeSelectedStageControlledQuotientExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

local instance nativeSelectedStageControlledQuotientManifold :
    IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

private theorem nativeStripMap_isEmbedding
    {A : StripData σ} {stage : Finset E} {i o : mixedStageChord G A stage} :
    IsEmbedding (fun v : {v : Strip A i o // v.Nonstationary} ↦ v.val.map) := by
  have h : IsEmbedding (fun v : Strip A i o ↦ v.map) := by
    refine ⟨⟨rfl⟩, ?_⟩
    intro v w h
    cases v
    cases w
    cases h
    rfl
  exact h.comp IsEmbedding.subtypeVal

/-- The native compact-open neighbourhood lifts continuously to zeros
of this exact weighted section, with the original regional uniqueness. -/
def HasActualWeightedInverse
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) : Prop :=
  ∃ O : Set Maps, IsOpen O ∧ u.map ∈ O ∧
    ∃ read : {m : Maps // m ∈ O ∧ ∃ v : Strip A i o, v.map = m} → StripW1p δ C.planes 4,
      Continuous read ∧ (∀ m, m.val = u.map → read m = 0) ∧
      ∀ m, read m ∈ C.chart.region ∧ C.chart.map (read m) = m.val ∧ C.chart.sectionMap (read m) = 0 ∧
        ∀ b : StripW1p δ C.planes 4, b ∈ C.chart.region →
          C.chart.map b = m.val → C.chart.sectionMap b = 0 → read m = b

/-- Use the supplied phase on an arbitrarily prescribed open native
neighbourhood of the same original strip. In particular this lets smooth
quotient coordinates retain the exact compact observation kernel and a
positive phase slope on every target representative. -/
theorem exists_completedPhysicalSection_controlledQuotient
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hn : u.Nonstationary)
    {orbit : StripW1p δ C.planes 4} (Q : ActualPhase C orbit)
    (hInverse : HasActualWeightedInverse G φ C)
    (controls : Set {v : Strip A i o // v.Nonstationary})
    (hControls : IsOpen controls) (hCentreControls : ⟨u,hn⟩ ∈ controls) :
    ∃ (Nbh : Set {v : Strip A i o // v.Nonstationary})
      (O : Set (Floer.StripModuli i o)),
      IsOpen Nbh ∧ Nbh ⊆ controls ∧ (⟨u, hn⟩ : {v : Strip A i o // v.Nonstationary}) ∈ Nbh ∧
        InjOn (stripPoint A i o) (Nbh ∩ {v | Q.phase 0 v.val.map = 0}) ∧
        IsOpen O ∧ stripPoint A i o ⟨u, hn⟩ ∈ O ∧
        let B := mixedStageCobordismRelativePhaseWeightedCarrier Q.window Nbh
          C.chart.sectionMap Q.slice C.chart.map
          (fun v : {v : Strip A i o // v.Nonstationary} ↦ v.val.map)
        (0 : StripW1p δ C.planes 4) ∈ B ∧
          ∃ H : B ≃ₜ O, ∀ (b : B) (v : {v : Strip A i o // v.Nonstationary}),
            v ∈ Nbh → C.chart.map b.val = v.val.map →
              (H b).val = stripPoint A i o v := by
  let NativeStrips := {v : Strip A i o // v.Nonstationary}
  obtain ⟨U, hU, huU, read, hRead, hReadCentre, hReadSpec⟩ :=
    hInverse
  let v₀ : NativeStrips := ⟨u, hn⟩
  let m (v : NativeStrips) : Maps := v.val.map
  have hm : IsEmbedding m := nativeStripMap_isEmbedding G (A := A)
    (i := i) (o := o)
  let V₁ := m ⁻¹' U
  have hV₁ : IsOpen V₁ := hU.preimage hm.continuous
  let Actual : Set Maps := {m₀ | m₀ ∈ U ∧ ∃ v : Strip A i o, v.map = m₀}
  let toActual (v : V₁) : Actual := ⟨m v.val, v.property, v.val.val, rfl⟩
  have hA : Continuous toActual :=
    (hm.continuous.comp continuous_subtype_val).subtype_mk (fun v : V₁ ↦ (toActual v).property)
  let R₁ (v : V₁) := read (toActual v)
  have hR₁ : Continuous R₁ := hRead.comp hA
  let v₁ : V₁ := ⟨v₀, huU⟩
  have hCentre : C.chart.sectionMap 0 = 0 := C.chart_centre.2.2
  have hR0 : R₁ v₁ = 0 := hReadCentre (toActual v₁) rfl
  let U₀ : Set V₁ := R₁ ⁻¹' Q.window
  let V₀ : Set NativeStrips := Subtype.val '' U₀
  have hV₀ : IsOpen V₀ := hV₁.isOpenMap_subtype_val U₀ (Q.window_open.preimage hR₁)
  have hv₀ : v₀ ∈ V₀ := by
    refine ⟨v₁, ?_, rfl⟩
    change R₁ v₁ ∈ Q.window
    rw [hR0]
    exact Q.window_zero
  have hD₀ : 0 < deriv (fun a ↦ Q.phase a u.map) 0 := by
    rw [Q.phase_slope.deriv]
    exact zero_lt_one
  obtain ⟨Nbh, hNbh, huNbh, hNbhV₀, hQuot⟩ :=
    exists_stripPhase_openSlice A i o v₀
      Q.phase Q.phase_continuous Q.phase_deriv_continuous Q.phase_zero hD₀
      Q.phase_shift (V₀ ∩ controls) (hV₀.inter hControls) ⟨hv₀,hCentreControls⟩
  have hSub : Nbh ⊆ V₁ := by
    intro v hv
    obtain ⟨w, _, rfl⟩ := (hNbhV₀ hv).1
    exact w.property
  let toV₁ (v : Nbh) : V₁ := ⟨v.val, hSub v.property⟩
  let R (v : Nbh) := R₁ (toV₁ v)
  have hR : Continuous R := hR₁.comp
    (continuous_subtype_val.subtype_mk (fun v : Nbh ↦ (toV₁ v).property))
  have hWin (v : Nbh) : R v ∈ Q.window := by
    obtain ⟨w, hw, he⟩ := (hNbhV₀ v.property).1
    have e : toV₁ v = w := Subtype.ext he.symm
    change R₁ (toV₁ v) ∈ Q.window
    rw [e]
    exact hw
  have hSpec (v : Nbh) :
      R v ∈ Q.window ∧ C.chart.map (R v) = m v.val ∧ C.chart.sectionMap (R v) = 0 ∧
        ∀ b ∈ Q.window, C.chart.map b = m v.val → C.chart.sectionMap b = 0 → R v = b := by
    have H := hReadSpec (toActual (toV₁ v))
    exact ⟨hWin v, H.2.1, H.2.2.1,
      fun b hb hbm hZ ↦ H.2.2.2 b (Q.window_region hb) hbm hZ⟩
  obtain ⟨O, hO, hq₀, H, hH⟩ :=
    exists_mixedStageCobordismRelativePhaseWeightedSliceHomeomorph
      Q.window Nbh C.chart.sectionMap Q.slice C.chart.map m (Q.phase 0)
      (stripPoint A i o) v₀ huNbh Q.phase_zero
      (C.tube.continuousOn_map.mono Q.window_region) hm Q.reads_slice R hR hSpec hQuot
  have hInj : InjOn (stripPoint A i o)
      (Nbh ∩ {v | Q.phase 0 v.val.map = 0}) := by
    intro v hv w hw' he
    exact congrArg Subtype.val (hQuot.injective (a₁ := ⟨v,hv⟩) (a₂ := ⟨w,hw'⟩) he)
  refine ⟨Nbh, O, hNbh, fun _ h ↦ (hNbhV₀ h).2, huNbh, hInj, hO, hq₀, ?_, H, hH⟩
  change (0 : StripW1p δ C.planes 4) ∈ Q.window ∧ C.chart.sectionMap 0 = 0 ∧ Q.slice 0 = 0 ∧
    ∃ v ∈ Nbh, C.chart.map 0 = m v
  exact ⟨Q.window_zero, hCentre, map_zero Q.slice, v₀, huNbh, C.chart_centre.2.1⟩

/-- Use the supplied phase on an arbitrarily prescribed open native
neighbourhood of the same original strip. In particular this lets smooth
quotient coordinates retain the exact compact observation kernel and a
positive phase slope on every target representative. -/
theorem exists_selectedStage_controlledQuotient
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (hn : u.Nonstationary)
    (Q : ActualPhase (selectedSection G φ P hw hs u) (selectedOrbit G φ P hw hs u))
    (controls : Set {v : Strip (P.data stage) i o // v.Nonstationary})
    (hControls : IsOpen controls) (hCentreControls : ⟨u,hn⟩ ∈ controls) :
    let C := selectedSection G φ P hw hs u
    ∃ (Nbh : Set {v : Strip (P.data stage) i o // v.Nonstationary})
      (O : Set (Floer.StripModuli i o)),
      IsOpen Nbh ∧ Nbh ⊆ controls ∧ (⟨u, hn⟩ : {v : Strip (P.data stage) i o // v.Nonstationary}) ∈ Nbh ∧
        InjOn (stripPoint (P.data stage) i o) (Nbh ∩ {v | Q.phase 0 v.val.map = 0}) ∧
        IsOpen O ∧ stripPoint (P.data stage) i o ⟨u, hn⟩ ∈ O ∧
        let B := mixedStageCobordismRelativePhaseWeightedCarrier Q.window Nbh
          C.chart.sectionMap Q.slice C.chart.map
          (fun v : {v : Strip (P.data stage) i o // v.Nonstationary} ↦ v.val.map)
        (0 : StripW1p δ C.planes 4) ∈ B ∧
          ∃ H : B ≃ₜ O, ∀ (b : B) (v : {v : Strip (P.data stage) i o // v.Nonstationary}),
            v ∈ Nbh → C.chart.map b.val = v.val.map →
              (H b).val = stripPoint (P.data stage) i o v := by
  exact exists_completedPhysicalSection_controlledQuotient G φ
    (selectedSection G φ P hw hs u) hn Q
    (exists_nativeSelectedStage_actualWeightedInverse G φ P hw hs u)
    controls hControls hCentreControls

end JainFirst.Pairwise.NativeSelectedStageQuotient


/-- info: 'JainFirst.Pairwise.NativeSelectedStageQuotient.exists_selectedStage_controlledQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageQuotient.exists_selectedStage_controlledQuotient


/-- info: 'JainFirst.Pairwise.NativeSelectedStageQuotient.exists_completedPhysicalSection_controlledQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageQuotient.exists_completedPhysicalSection_controlledQuotient

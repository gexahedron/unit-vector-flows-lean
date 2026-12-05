module

public import JainFirst.Analysis.RegularRepresentedQuotient
public import JainFirst.Pairwise.NativeSelectedStageRepresentedQuotient
public import JainFirst.Pairwise.NativeSelectedStageActualWeightedInverse
public import JainFirst.Pairwise.NativeSelectedStageControlledQuotient
public import JainFirst.Pairwise.NativeSelectedStageSmoothNativeZero
public import JainFirst.Floer.SplitProductStationaryInsertion
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.StripSpaces

/-! A smooth weighted representative chart on the original native
translation quotient at a nonstationary proper-stage strip. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageQuotient

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedTranslation
open JainFirst.Pairwise.NativeSelectedStageSmooth
open JainFirst.Pairwise.NativeSelectedStageInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "Square" => ChordInterval × ChordInterval
local notation "Maps" => C(Square, Pt)
local notation "σ" => sphereProductForm D

local instance nativeSelectedStageRegularQuotientExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

local instance nativeSelectedStageRegularQuotientManifold :
    IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- For the original selected section with onto linearization, the
native quotient near a nonstationary strip has a chart
modelled on the finite kernel of its exact phase-restricted derivative.
The inverse is represented smoothly in the original weighted space. -/
theorem exists_completedPhysicalSection_regularQuotient_atPhase
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hn : u.Nonstationary)
    (hFred : C.linearization.IsFredholm) (hOn : Surjective C.linearization)
    {orbit : StripW1p δ C.planes 4} (hOrbit : C.linearization orbit = 0)
    (Q : ActualPhase C orbit) (hInverse : HasActualWeightedInverse G φ C)
    (hRecovery : ∀ b ∈ Q.window, C.chart.sectionMap b = 0 →
      ∃ v : Strip A i o, v.map = C.chart.map b)
    (controls : Set {v : Strip A i o // v.Nonstationary})
    (hControls : IsOpen controls) (hCentreControls : ⟨u,hn⟩ ∈ controls) :
    ∃ (Nbh : Set {v : Strip A i o // v.Nonstationary}),
      IsOpen Nbh ∧ Nbh ⊆ controls ∧
        InjOn (stripPoint A i o) (Nbh ∩ {v | Q.phase 0 v.val.map = 0}) ∧
      Nonempty (RegularQuotientCoordinates (X := Q.slice.ker) (C.linearization.comp Q.slice.ker.subtypeL)
        (stripPoint A i o ⟨u,hn⟩) (fun (b : Q.slice.ker) q ↦
          b.val ∈ Q.window ∧ C.chart.sectionMap b.val = 0 ∧
          ∃ v : {v : Strip A i o // v.Nonstationary},
            v ∈ Nbh ∧ C.chart.map b.val = v.val.map ∧ q = stripPoint A i o v)) := by
  let X := StripW1p δ C.planes 4
  let : CompleteSpace X := Submodule.topologicalClosure.completeSpace _
  obtain ⟨Nbh,O,hNbh,hSub,huNbh,hInj,hO,_,hb₀,H,hH⟩ :=
    exists_completedPhysicalSection_controlledQuotient G φ C hn Q hInverse controls hControls hCentreControls
  let Strips := Strip A i o
  let Moving := {v : Strips // v.Nonstationary}
  let m (v : Strips) : Maps := v.map
  have hm : IsEmbedding m := by
    refine ⟨⟨rfl⟩, ?_⟩
    intro v w h
    cases v
    cases w
    cases h
    rfl
  let B := mixedStageCobordismRelativePhaseWeightedCarrier Q.window Nbh
    C.chart.sectionMap Q.slice C.chart.map (fun v : Moving ↦ v.val.map)
  let Z := {x : Q.slice.ker // C.chart.sectionMap x.val = 0}
  let j (b : B) : Z := ⟨⟨b.val, b.property.2.2.1⟩, b.property.2.1⟩
  let p (z : Z) : X := z.val.val
  have hp : IsEmbedding p := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hj : Continuous j :=
    (continuous_subtype_val.subtype_mk (fun b : B ↦ (j b).val.property)).subtype_mk
      (fun b ↦ (j b).property)
  have hjEmb : IsEmbedding j :=
    IsEmbedding.of_comp hj hp.continuous (show IsEmbedding (Subtype.val : B → X) from
      IsEmbedding.subtypeVal)
  let V : Set Strips := (Subtype.val : Moving → Strips) '' Nbh
  have hV : IsOpen V :=
    (JainFirst.Floer.SplitProduct.isOpen_nonstationary i o).isOpenMap_subtype_val Nbh hNbh
  have hwOpen : IsOpen (p ⁻¹' Q.window) := Q.window_open.preimage hp.continuous
  have hPhys : ContinuousOn (C.chart.map ∘ p) (p ⁻¹' Q.window) :=
    (C.tube.continuousOn_map.mono Q.window_region).comp hp.continuous.continuousOn
      (fun _ hz ↦ hz)
  have hActual (z : Z) (hz : z ∈ p ⁻¹' Q.window) : ∃ v : Strips, C.chart.map (p z) = m v := by
    obtain ⟨v,hv⟩ := hRecovery (p z) hz z.property
    exact ⟨v,hv.symm⟩
  have hRange : range j =
      {z | z ∈ p ⁻¹' Q.window ∧ ∃ v ∈ V, (C.chart.map ∘ p) z = m v} := by
    ext z
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨v,hv,he⟩ := b.property.2.2.2
      exact ⟨b.property.1,v.val,⟨v,hv,rfl⟩,he⟩
    · rintro ⟨hz,_,⟨v,hv,rfl⟩,he⟩
      let b : B := ⟨p z,hz,z.property,z.val.property,v,hv,he⟩
      exact ⟨b,Subtype.ext (Subtype.ext rfl)⟩
  have hjOpen : IsOpenEmbedding j := ⟨hjEmb, by
    rw [hRange]
    exact isOpen_representedZeroRegion hwOpen hV hm hPhys hActual⟩
  let q (b : B) := (H b).val
  have hq : IsOpenEmbedding q := hO.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
  let b₀ : B := ⟨0,hb₀⟩
  have hSmooth : ContDiffOn ℝ ∞ C.chart.sectionMap C.chart.region :=
    C.realized.2.2.2.2.2.2.2.1
  obtain ⟨hFin,_,⟨R⟩⟩ := exists_regularPhaseZeroCoordinates Q.slice
    orbit C.tube.region_isOpen C.tube.zero_mem_region
    hSmooth C.hasFDerivAt hFred hOn
    C.chart_centre.2.2 Q.slice_normalized hOrbit
  have hj₀ : j b₀ = ⟨0,C.chart_centre.2.2⟩ := Subtype.ext (Subtype.ext rfl)
  have hq₀ : q b₀ = stripPoint A i o ⟨u,hn⟩ :=
    hH b₀ ⟨u,hn⟩ huNbh C.chart_centre.2.1
  refine ⟨Nbh,hNbh,hSub,hInj,exists_regularRepresentedQuotientCoordinates R hFin j q hjOpen hq b₀ hj₀ hq₀ ?_⟩
  intro b
  obtain ⟨v,hv,hmv⟩ := b.property.2.2.2
  exact ⟨b.property.1,b.property.2.1,v,hv,hmv,hH b v hv hmv⟩

/-- For the original selected section with onto linearization, the
native quotient near a nonstationary proper-stage strip has a chart
modelled on the finite kernel of its exact phase-restricted derivative.
The inverse is represented smoothly in the original weighted space. -/
theorem exists_selectedStage_regularQuotient_atPhase
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (hn : u.Nonstationary)
    (hOn : Surjective (selectedSection G φ P hw hs u).linearization)
    (Q : ActualPhase (selectedSection G φ P hw hs u) (selectedOrbit G φ P hw hs u))
    (controls : Set {v : Strip (P.data stage) i o // v.Nonstationary})
    (hControls : IsOpen controls) (hCentreControls : ⟨u,hn⟩ ∈ controls) :
    let C := selectedSection G φ P hw hs u
    ∃ (Nbh : Set {v : Strip (P.data stage) i o // v.Nonstationary}),
      IsOpen Nbh ∧ Nbh ⊆ controls ∧
        InjOn (stripPoint (P.data stage) i o) (Nbh ∩ {v | Q.phase 0 v.val.map = 0}) ∧
      Nonempty (RegularQuotientCoordinates (X := Q.slice.ker) (C.linearization.comp Q.slice.ker.subtypeL)
        (stripPoint (P.data stage) i o ⟨u,hn⟩) (fun (b : Q.slice.ker) q ↦
          b.val ∈ Q.window ∧ C.chart.sectionMap b.val = 0 ∧
          ∃ v : {v : Strip (P.data stage) i o // v.Nonstationary},
            v ∈ Nbh ∧ C.chart.map b.val = v.val.map ∧ q = stripPoint (P.data stage) i o v)) := by
  let C := selectedSection G φ P hw hs u
  exact exists_completedPhysicalSection_regularQuotient_atPhase G φ C hn
    (selectedSection_fredholm G φ P hw hs u).1 hOn
    (selectedOrbit_linearization G φ P hw hs u) Q
    (exists_nativeSelectedStage_actualWeightedInverse G φ P hw hs u)
    (fun b hb hz ↦ exists_nativeStrip_of_selectedZero G φ P hw hs u b (Q.window_region hb) hz)
    controls hControls hCentreControls

/-- For the original selected section with onto linearization, the
native quotient near a nonstationary proper-stage strip has a chart
modelled on the finite kernel of its exact phase-restricted derivative.
The inverse is represented smoothly in the original weighted space. -/
theorem exists_selectedStage_regularQuotient
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (hn : u.Nonstationary)
    (hOn : Surjective (selectedSection G φ P hw hs u).linearization) :
    let C := selectedSection G φ P hw hs u
    ∃ (Q : ActualPhase C (selectedOrbit G φ P hw hs u)),
      Nonempty (RegularQuotientCoordinates (X := Q.slice.ker) (C.linearization.comp Q.slice.ker.subtypeL)
        (stripPoint (P.data stage) i o ⟨u,hn⟩) (fun (b : Q.slice.ker) q ↦
          b.val ∈ Q.window ∧ C.chart.sectionMap b.val = 0 ∧
          ∃ v : {v : Strip (P.data stage) i o // v.Nonstationary},
            C.chart.map b.val = v.val.map ∧ q = stripPoint (P.data stage) i o v)) := by
  obtain ⟨Q⟩ := exists_actualPhase G φ P hw hs u hn
  obtain ⟨_,_,_,_,⟨R⟩⟩ :=
    exists_selectedStage_regularQuotient_atPhase G φ P hw hs u hn hOn Q univ
      isOpen_univ (mem_univ _)
  refine ⟨Q,⟨{ R with rep_spec := ?_ }⟩⟩
  intro k hk
  obtain ⟨hW,hZ,v,_,hMap,hQuot⟩ := R.rep_spec k hk
  exact ⟨hW,hZ,v,hMap,hQuot⟩

end JainFirst.Pairwise.NativeSelectedStageQuotient

/-- info: 'JainFirst.Pairwise.NativeSelectedStageQuotient.exists_selectedStage_regularQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageQuotient.exists_selectedStage_regularQuotient


/-- info: 'JainFirst.Pairwise.NativeSelectedStageQuotient.exists_selectedStage_regularQuotient_atPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageQuotient.exists_selectedStage_regularQuotient_atPhase


/-- info: 'JainFirst.Pairwise.NativeSelectedStageQuotient.exists_completedPhysicalSection_regularQuotient_atPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageQuotient.exists_completedPhysicalSection_regularQuotient_atPhase

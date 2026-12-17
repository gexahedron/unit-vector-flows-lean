module

public import JainFirst.Pairwise.NativeSelectedStageZeroEnergy
public import JainFirst.Pairwise.NativeSelectedStageActualWeightedInverse
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart

/-!
# Actual native strips from all zeros of the retained section

Every zero in the full original coordinate region is a genuine smooth,
finite-energy strip with exactly the original compactified map.  The
previously constructed actual weighted inverse therefore identifies a
neighbourhood of native strips with all regional zeros, without a separate
physical-representability condition.  The selected member, positive weight,
frame, tube, boundary planes and complete chord paths remain unchanged.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.SelectedStageZero

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection
  JainFirst.Pairwise.NativeSelectedStageInverse

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => Dt → UnitSphere
local notation "σ" => sphereProductForm Dt

local instance nativeRecoveryExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance nativeRecoveryManifold : IsManifold (sphereProductModel Dt) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dt, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : Dt ↦ 𝓡 2) (M := fun _ : Dt ↦ UnitSphere)

/-- Native strips have no extra data once their full compactified maps agree. -/
theorem nativeStrip_map_injective
    {A : StripData σ} {stage : Finset E} {i o : mixedStageChord G A stage} :
    Injective (fun v : Strip A i o ↦ v.map) := by
  intro v w h
  cases v
  cases w
  cases h
  rfl

/-- The topology remains the original topology induced by compactified maps. -/
theorem nativeStrip_map_isEmbedding
    {A : StripData σ} {stage : Finset E} {i o : mixedStageChord G A stage} :
    IsEmbedding (fun v : Strip A i o ↦ v.map) :=
  ⟨IsInducing.induced _, nativeStrip_map_injective G⟩

/-- The actual strip of any regional zero of the unchanged selected section. -/
def selectedSection_nativeStrip
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (P.data stage) stage} (u : Strip (P.data stage) i o)
    (b : StripW1p δ (selectedSection G φ P hw hs u).planes 4)
    (hb : b ∈ (selectedSection G φ P hw hs u).chart.region)
    (hz : (selectedSection G φ P hw hs u).chart.sectionMap b = 0) :
    Strip (P.data stage) i o := by
  have hr := selectedSection_zero_recovery G φ P hw hs u b hb hz
  exact
    { map := (selectedSection G φ P hw hs u).chart.map b
      atOutput := fun t ↦ (hr.2.2.2.2 t).1
      atInput := fun t ↦ (hr.2.2.2.2 t).2
      atLower := hr.2.2.1
      atUpper := hr.2.2.2.1
      smooth := hr.1
      equation := hr.2.1
      finiteEnergy := selectedSection_zero_finiteEnergy G φ P hw hs u b hb hz }

/-- Recovery is equality of the full map, including both chord ends. -/
theorem selectedSection_nativeStrip_map
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (P.data stage) stage} (u : Strip (P.data stage) i o)
    (b : StripW1p δ (selectedSection G φ P hw hs u).planes 4)
    (hb : b ∈ (selectedSection G φ P hw hs u).chart.region)
    (hz : (selectedSection G φ P hw hs u).chart.sectionMap b = 0) :
    (selectedSection_nativeStrip G φ P hw hs u b hb hz).map =
      (selectedSection G φ P hw hs u).chart.map b := rfl

/-- The distinguished zero recovers the original centre itself. -/
theorem selectedSection_nativeStrip_zero
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (P.data stage) stage} (u : Strip (P.data stage) i o) :
    selectedSection_nativeStrip G φ P hw hs u 0
      (selectedSection G φ P hw hs u).tube.zero_mem_region
      (selectedSection G φ P hw hs u).chart_centre.2.2 = u := by
  apply nativeStrip_map_injective G
  exact (selectedSection G φ P hw hs u).chart_centre.2.1

/-- All zeros near the native centre, without a representability premise,
are homeomorphic to the original native strip neighbourhood. -/
theorem exists_selectedSection_nativeZeroHomeomorph
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (P.data stage) stage} (u : Strip (P.data stage) i o) :
    let C := selectedSection G φ P hw hs u
    ∃ O : Set C(ChordInterval × ChordInterval, Pt), IsOpen O ∧ u.map ∈ O ∧
      ∃ H : {b : StripW1p δ C.planes 4 //
          b ∈ C.chart.region ∧ C.chart.map b ∈ O ∧ C.chart.sectionMap b = 0} ≃ₜ
        {v : Strip (P.data stage) i o // v.map ∈ O},
        ∀ b, (H b).val.map = C.chart.map b.val := by
  let C := selectedSection G φ P hw hs u
  obtain ⟨O,hO,huO,read,hRead,_,hSpec⟩ :=
    exists_nativeSelectedStage_actualWeightedInverse G φ P hw hs u
  let Z := {b : StripW1p δ C.planes 4 //
    b ∈ C.chart.region ∧ C.chart.map b ∈ O ∧ C.chart.sectionMap b = 0}
  let N := {v : Strip (P.data stage) i o // v.map ∈ O}
  let Actual := {m : C(ChordInterval × ChordInterval, Pt) //
    m ∈ O ∧ ∃ v : Strip (P.data stage) i o, v.map = m}
  let actual (v : N) : Actual := ⟨v.val.map,v.property,v.val,rfl⟩
  let forward (b : Z) : N :=
    ⟨selectedSection_nativeStrip G φ P hw hs u b.val b.property.1 b.property.2.2,
      b.property.2.1⟩
  let backward (v : N) : Z :=
    ⟨read (actual v),(hSpec (actual v)).1,
      (hSpec (actual v)).2.1.symm ▸ v.property,(hSpec (actual v)).2.2.1⟩
  have hf : Continuous forward := by
    apply Continuous.subtype_mk
    apply (nativeStrip_map_isEmbedding G).isInducing.continuous_iff.2
    exact C.tube.continuousOn_map.comp_continuous continuous_subtype_val
      (fun b : Z ↦ b.property.1)
  have ha : Continuous actual :=
    ((nativeStrip_map_isEmbedding G).continuous.comp continuous_subtype_val).subtype_mk
      (fun v : N ↦ (actual v).property)
  have hb : Continuous backward :=
    (hRead.comp ha).subtype_mk (fun v : N ↦ (backward v).property)
  let H : Z ≃ₜ N :=
    { toFun := forward
      invFun := backward
      left_inv := fun b ↦ Subtype.ext
        ((hSpec (actual (forward b))).2.2.2 b.val b.property.1 rfl b.property.2.2)
      right_inv := fun v ↦ Subtype.ext
        (nativeStrip_map_injective G ((hSpec (actual v)).2.1))
      continuous_toFun := hf
      continuous_invFun := hb }
  exact ⟨O,hO,huO,H,fun _ ↦ rfl⟩

end JainFirst.Pairwise.SelectedStageZero

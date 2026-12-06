module

public import JainFirst.Pairwise.NativeSelectedStageActualPhase
public import JainFirst.Analysis.RepresentedZeroQuotientRestriction
public import JainFirst.Pairwise.NativeSelectedStageActualWeightedInverse
public import JainFirst.Pairwise.NativeSelectedStageControlledQuotient
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
public import JainFirst.Native.StripLocalPhaseQuotient
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.StripTopologyCore
import Mathlib.Topology.ContinuousMap.Compact

/-! The original native represented quotient for any completed physical
section with its actual weighted inverse and supplied normalized phase.
There is no nonempty-stage premise, no datum or weight choice, and no
abstract finite observation chart substituted for the sliced carrier. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageQuotient

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedTranslation
open JainFirst.Pairwise.NativeSelectedStageInverse
open JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "Square" => ChordInterval × ChordInterval
local notation "Maps" => C(Square, Pt)
local notation "σ" => sphereProductForm D

local instance nativeSelectedStageRepresentedQuotientExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

local instance nativeSelectedStageRepresentedQuotientManifold :
    IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

private theorem baseNativeStripMap_isEmbedding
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

/-- The actual weighted phase-zero carrier of the supplied completed
section is homeomorphic to an open neighbourhood of the original quotient
point. This applies at the empty stage without changing its section or δ. -/
theorem exists_completedPhysicalSection_representedQuotient_atPhase
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hn : u.Nonstationary)
    {orbit : StripW1p δ C.planes 4} (Q : ActualPhase C orbit)
    (hInverse : HasActualWeightedInverse G φ C) :
    ∃ (Nbh : Set {v : Strip A i o // v.Nonstationary})
      (O : Set (Floer.StripModuli i o)),
      IsOpen Nbh ∧ (⟨u, hn⟩ : {v : Strip A i o // v.Nonstationary}) ∈ Nbh ∧
        IsOpen O ∧ stripPoint A i o ⟨u, hn⟩ ∈ O ∧
        let B := mixedStageCobordismRelativePhaseWeightedCarrier Q.window Nbh
          C.chart.sectionMap Q.slice C.chart.map
          (fun v : {v : Strip A i o // v.Nonstationary} ↦ v.val.map)
        (0 : StripW1p δ C.planes 4) ∈ B ∧
          ∃ H : B ≃ₜ O, ∀ (b : B) (v : {v : Strip A i o // v.Nonstationary}),
            v ∈ Nbh → C.chart.map b.val = v.val.map →
              (H b).val = stripPoint A i o v := by
  obtain ⟨Nbh,O,hNbh,_,huNbh,_,hO,hq₀,hZero,H,hH⟩ :=
    exists_completedPhysicalSection_controlledQuotient G φ C hn Q hInverse
      univ isOpen_univ (mem_univ _)
  exact ⟨Nbh,O,hNbh,huNbh,hO,hq₀,hZero,H,hH⟩

/-- After shrinking only the region of the SAME section, every sliced
regional zero has a native representative and these representatives give
an open embedding into the original translation quotient. The native
recovery premise is for the original completed equation, not an assumed
quotient embedding. -/
theorem exists_completedPhysicalSection_nativeSliceEmbedding
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hn : u.Nonstationary)
    {orbit : StripW1p δ C.planes 4} (Q : ActualPhase C orbit)
    (hInverse : HasActualWeightedInverse G φ C)
    (K : Set (StripW1p δ C.planes 4)) (hK : IsOpen K) (hK0 : 0 ∈ K)
    (hRecovery : ∀ b ∈ Q.window, C.chart.sectionMap b = 0 →
      ∃ v : Strip A i o, v.map = C.chart.map b) :
    ∃ N : Set (StripW1p δ C.planes 4), IsOpen N ∧ 0 ∈ N ∧ N ⊆ Q.window ∧ N ⊆ K ∧
      ∃ r : {b : Q.slice.ker // b.val ∈ N ∧ C.chart.sectionMap b.val = 0} →
          {v : Strip A i o // v.Nonstationary},
        (∀ b, (r b).val.map = C.chart.map b.val.val) ∧
          IsOpenEmbedding (fun b ↦ stripPoint A i o (r b)) ∧
            (⟨u,hn⟩ : {v : Strip A i o // v.Nonstationary}) ∈ range r := by
  let State := StripW1p δ C.planes 4
  let Native := {v : Strip A i o // v.Nonstationary}
  let v₀ : Native := ⟨u,hn⟩
  let m (v : Native) : Maps := v.val.map
  obtain ⟨Nbh,O,hNbh,huNbh,hO,_,_,H,hH⟩ :=
    exists_completedPhysicalSection_representedQuotient_atPhase G φ C hn Q hInverse
  let B := mixedStageCobordismRelativePhaseWeightedCarrier Q.window Nbh
    C.chart.sectionMap Q.slice C.chart.map m
  have hMapInd : IsInducing (fun v : Strip A i o ↦ v.map) := IsInducing.induced _
  have hmInd : IsInducing m := hMapInd.comp (IsInducing.induced _)
  obtain ⟨Ω,hΩ,hΩNbh⟩ := hmInd.isOpen_iff.mp hNbh
  obtain ⟨s,s',t,hDistinct⟩ := hn
  let distinct : Set Maps := {f | f (stripParameter s,t) ≠ f (stripParameter s',t)}
  have hDistinctOpen : IsOpen distinct :=
    isOpen_ne_fun (continuous_eval_const _) (continuous_eval_const _)
  let N := (Q.window ∩ K) ∩ C.chart.map ⁻¹' (Ω ∩ distinct)
  have hNR : Q.window ∩ K ⊆ C.chart.region := fun _ hb ↦ Q.window_region hb.1
  have hN : IsOpen N := (C.tube.continuousOn_map.mono hNR).isOpen_inter_preimage
    (Q.window_open.inter hK) (hΩ.inter hDistinctOpen)
  have hN0 : (0 : State) ∈ N := by
    refine ⟨⟨Q.window_zero,hK0⟩,?_,?_⟩
    · rw [C.chart_centre.2.1]
      exact show m v₀ ∈ Ω from (show v₀ ∈ m ⁻¹' Ω from hΩNbh.symm ▸ huNbh)
    · change C.chart.map 0 (stripParameter s,t) ≠ C.chart.map 0 (stripParameter s',t)
      rw [C.chart_centre.2.1]
      exact hDistinct
  let Z := {b : State // b ∈ N ∧ C.chart.sectionMap b = 0}
  let rep (b : Z) : Strip A i o := (hRecovery b.val b.property.1.1.1 b.property.2).choose
  have hRepMap (b : Z) : (rep b).map = C.chart.map b.val :=
    (hRecovery b.val b.property.1.1.1 b.property.2).choose_spec
  have hRepNon (b : Z) : (rep b).Nonstationary := by
    change ∃ (a a' : ℝ) (t : ChordInterval),
      (rep b).map (stripParameter a,t) ≠ (rep b).map (stripParameter a',t)
    rw [hRepMap]
    exact ⟨s,s',t,b.property.1.2.2⟩
  let r (b : Z) : Native := ⟨rep b,hRepNon b⟩
  have hrMap (b : Z) : (r b).val.map = C.chart.map b.val := hRepMap b
  have hrNbh (b : Z) : r b ∈ Nbh := by
    rw [← hΩNbh]
    change (r b).val.map ∈ Ω
    rw [hrMap]
    exact b.property.1.2.1
  have hB (x : State) (hx : x ∈ N) : x ∈ B ↔ C.chart.sectionMap x = 0 ∧ Q.slice x = 0 := by
    constructor
    · intro hb
      change x ∈ Q.window ∧ C.chart.sectionMap x = 0 ∧ Q.slice x = 0 ∧
        ∃ v ∈ Nbh, C.chart.map x = m v at hb
      exact ⟨hb.2.1,hb.2.2.1⟩
    · rintro ⟨hz,hslice⟩
      let b : Z := ⟨x,hx,hz⟩
      change x ∈ Q.window ∧ C.chart.sectionMap x = 0 ∧ Q.slice x = 0 ∧
        ∃ v ∈ Nbh, C.chart.map x = m v
      exact ⟨hx.1.1,hz,hslice,r b,hrNbh b,(hrMap b).symm⟩
  let Zs := {b : Q.slice.ker // b.val ∈ N ∧ C.chart.sectionMap b.val = 0}
  let repr (b : Zs) := r ⟨b.val.val,b.property⟩
  have hQuotient : IsOpenEmbedding (fun b : Zs ↦ stripPoint A i o (repr b)) := by
    have h : IsOpenEmbedding (fun b : Zs ↦
        (H ⟨b.val.val,(hB _ b.property.1).2 ⟨b.property.2,b.val.property⟩⟩).val) :=
      isOpenEmbedding_representedZeroQuotient (X := State) C.chart.sectionMap Q.slice N hN B hB
        O hO H
    have he : (fun b : Zs ↦
        (H ⟨b.val.val,(hB _ b.property.1).2 ⟨b.property.2,b.val.property⟩⟩).val) =
        (fun b : Zs ↦ stripPoint A i o (repr b)) := by
      funext b
      exact hH _ (repr b) (hrNbh ⟨b.val.val,b.property⟩) (hrMap ⟨b.val.val,b.property⟩).symm
    exact (congrArg IsOpenEmbedding he).mp h
  have hCentre : v₀ ∈ range repr := by
    let b₀ : Zs := ⟨0,hN0,C.chart_centre.2.2⟩
    refine ⟨b₀,Subtype.ext ?_⟩
    have hMaps : (repr b₀).val.map = u.map :=
      (hrMap ⟨b₀.val.val,b₀.property⟩).trans C.chart_centre.2.1
    have hNative : repr b₀ = v₀ :=
      (baseNativeStripMap_isEmbedding G (A := A) (i := i) (o := o)).injective hMaps
    exact congrArg Subtype.val hNative
  exact ⟨N,hN,hN0,(fun _ hb ↦ hb.1.1),(fun _ hb ↦ hb.1.2),repr,
    (fun b ↦ hrMap ⟨b.val.val,b.property⟩),hQuotient,hCentre⟩

end JainFirst.Pairwise.NativeSelectedStageQuotient

/-- info: 'JainFirst.Pairwise.NativeSelectedStageQuotient.exists_completedPhysicalSection_representedQuotient_atPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageQuotient.exists_completedPhysicalSection_representedQuotient_atPhase

/-- info: 'JainFirst.Pairwise.NativeSelectedStageQuotient.exists_completedPhysicalSection_nativeSliceEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageQuotient.exists_completedPhysicalSection_nativeSliceEmbedding

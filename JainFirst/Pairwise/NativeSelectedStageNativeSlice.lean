module

public import JainFirst.Pairwise.NativeSelectedStageNativeRecovery
public import JainFirst.Pairwise.NativeSelectedStageActualPhase
public import JainFirst.Native.StripForwardPhaseSlice
import all JainFirst.Floer.StripCore
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart

/-!
# All regional sliced zeros in the original native quotient

The realization includes every sufficiently small zero of the retained
section.  Smoothness, finite energy, the original boundary conditions and
the complete original chord paths are supplied by native recovery, rather
than assumed as a representability condition.  The actual physical phase
then gives a continuous injective realization in the native quotient.
Smooth transition maps between quotient charts remain a separate question.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageQuotient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedTranslation
  JainFirst.Pairwise.SelectedStageZero

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => Dt → UnitSphere
local notation "Maps" => C(ChordInterval × ChordInterval, Pt)
local notation "σ" => sphereProductForm Dt

local instance nativeSliceExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance nativeSliceManifold : IsManifold (sphereProductModel Dt) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dt, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : Dt ↦ 𝓡 2) (M := fun _ : Dt ↦ UnitSphere)

/-- Every nearby linear-phase zero, with no supplied native representative,
maps continuously and injectively to the unchanged translation quotient. -/
theorem exists_selectedStage_nativeForwardSlice
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (P.data stage) stage} (u : Strip (P.data stage) i o)
    (hn : u.Nonstationary) :
    let C := selectedSection G φ P hw hs u
    ∃ (Q : ActualPhase C (selectedOrbit G φ P hw hs u))
      (N : Set (StripW1p δ C.planes 4)),
      IsOpen N ∧ (0 : StripW1p δ C.planes 4) ∈ N ∧ N ⊆ Q.window ∧
      ∃ q : {b : Q.slice.ker // b.val ∈ N ∧ C.chart.sectionMap b.val = 0} →
          Floer.StripModuli i o,
        Continuous q ∧ Injective q ∧
        ∀ hN₀ : (0 : StripW1p δ C.planes 4) ∈ N,
          q ⟨⟨0,map_zero Q.slice⟩,hN₀,C.chart_centre.2.2⟩ =
            stripPoint (P.data stage) i o ⟨u,hn⟩ := by
  let C := selectedSection G φ P hw hs u
  let Native := {v : Strip (P.data stage) i o // v.Nonstationary}
  obtain ⟨Q⟩ := exists_actualPhase G φ P hw hs u hn
  obtain ⟨O,hO,huO,H,hH⟩ := exists_selectedSection_nativeZeroHomeomorph G φ P hw hs u
  have hnWitness := hn
  obtain ⟨s,s',t,ht⟩ := hnWitness
  let Ω : Set Maps := {m | m (stripParameter s,t) ≠ m (stripParameter s',t)}
  have hΩ : IsOpen Ω := isOpen_ne_fun (continuous_eval_const _)
    (continuous_eval_const _)
  let N := Q.window ∩ C.chart.map ⁻¹' (O ∩ Ω)
  have hMap : ContinuousOn C.chart.map Q.window :=
    C.tube.continuousOn_map.mono Q.window_region
  have hN : IsOpen N := hMap.isOpen_inter_preimage Q.window_open (hO.inter hΩ)
  have hN₀ : (0 : StripW1p δ C.planes 4) ∈ N := by
    refine ⟨Q.window_zero,?_⟩
    change C.chart.map 0 ∈ O ∩ Ω
    rw [C.chart_centre.2.1]
    exact ⟨huO,ht⟩
  let Z := {b : StripW1p δ C.planes 4 // b ∈ N ∧ C.chart.sectionMap b = 0}
  let toFull (b : Z) : {b : StripW1p δ C.planes 4 //
      b ∈ C.chart.region ∧ C.chart.map b ∈ O ∧ C.chart.sectionMap b = 0} :=
    ⟨b.val,Q.window_region b.property.1.1,b.property.1.2.1,b.property.2⟩
  let r (b : Z) : Native := by
    refine ⟨(H (toFull b)).val,s,s',t,?_⟩
    rw [hH]
    exact b.property.1.2.2
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (H.continuous.comp
      (continuous_subtype_val.subtype_mk (fun b : Z ↦ (toFull b).property)))
  have hrInj : Injective r := by
    intro b c h
    have hrEq : (r b).val = (r c).val := congrArg (fun v : Native ↦ v.val) h
    have he : H (toFull b) = H (toFull c) := Subtype.ext hrEq
    have hState : (toFull b).val = (toFull c).val := congrArg
      (fun z : {b : StripW1p δ C.planes 4 //
        b ∈ C.chart.region ∧ C.chart.map b ∈ O ∧ C.chart.sectionMap b = 0} ↦ z.val)
      (H.injective he)
    exact Subtype.ext hState
  have hrMap (b : Z) : (r b).val.map = C.chart.map b.val := hH (toFull b)
  have hr₀ : ∃ b : Z, b.val = 0 ∧ r b = (⟨u,hn⟩ : Native) := by
    let b : Z := ⟨0,hN₀,C.chart_centre.2.2⟩
    refine ⟨b,rfl,Subtype.ext (nativeStrip_map_injective G ?_)⟩
    exact (hrMap b).trans C.chart_centre.2.1
  have hD₀ : 0 < deriv (fun a ↦ Q.phase a u.map) 0 := by
    rw [Q.phase_slope.deriv]
    exact zero_lt_one
  obtain ⟨N',hN',hN'₀,hSub,r',_,_,_,hr'₀,hq,hqInj⟩ :=
    exists_stripPhase_forwardSlice (P.data stage) i o ⟨u,hn⟩
      C.chart.map C.chart.sectionMap N hN hN₀ (hMap.mono (fun _ hb ↦ hb.1))
      r hr hrInj hrMap hr₀ Q.slice Q.phase Q.phase_continuous Q.phase_deriv_continuous
      Q.phase_zero hD₀ Q.phase_shift Set.univ isOpen_univ (mem_univ _)
      (fun b hb _ ↦ Q.reads_slice b hb.1)
  let q (b : {b : Q.slice.ker // b.val ∈ N' ∧ C.chart.sectionMap b.val = 0}) :=
    stripPoint (P.data stage) i o (r' ⟨b.val.val,b.property⟩)
  refine ⟨Q,N',hN',hN'₀,fun b hb ↦ (hSub hb).1,q,hq,hqInj,?_⟩
  intro hzero
  obtain ⟨b,hb,hrb⟩ := hr'₀
  have he : (⟨0,hzero,C.chart_centre.2.2⟩ :
      {b : StripW1p δ C.planes 4 // b ∈ N' ∧ C.chart.sectionMap b = 0}) = b :=
    Subtype.ext hb.symm
  change stripPoint (P.data stage) i o (r' ⟨0,hzero,C.chart_centre.2.2⟩) = _
  rw [he,hrb]

end JainFirst.Pairwise.NativeSelectedStageQuotient

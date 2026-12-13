module

public import JainFirst.Unconditional.MovingEndInverse.ReadFar
public import JainFirst.Unconditional.MovingEndInverse.Recorded
public import JainFirst.Unconditional.MovingHomotopyLevels.Graph

/-! An additional level carries the very label specified by its position, because both
readings of the original lower track agree at the translated origin. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingEndInverse

open MovingHomotopyLevels

open ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, R2)

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.Unconditional.CylindricalEndData.Boundary JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationChordEnds

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

set_option quotPrecheck false
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "RD" => RemainingDart edge
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef Up hUp hR WB s a Aret forward

set_option quotPrecheck false
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef Up hUp a))
local notation "Lend" => (fun b' : Bool ↦ Lret (if b' then chordFinish else chordStart))
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

open Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving

variable
  (Kfirst : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef Up hUp WB a forward
local notation "Lrev" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a (!forward)

variable {T : ℕ → ℝ}


open ContinuationRemovable ContinuationChordEnds ContinuationChordMatching

local notation "nativeD" => ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD)
local notation "Start" => HamiltonianChord Aret (Lret chordStart) Uret
local notation "Finish" => HamiltonianChord Aret (Lret chordFinish) Uret

local notation "watch" i:max o:max => Seen (D := datum ∘ T) (low := track ∘ T)
  (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o)
local notation "atWindow" i:max o:max => Profile (D := datum ∘ T) (low := track ∘ T)
  (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o)
local notation "sol" t:max i:max o:max => ContinuationStrip (datum t) (track t)
  (fun _ ↦ Uret) (Subtype.val i) (Subtype.val o)
local notation "massAt" i:max o:max => mass (D := datum ∘ T) (low := track ∘ T)
  (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o)

open MovingTransitionIntegral
local notation "Level" => Layer (NativeCylindricalEdgeFirst.edgeForm RD)
local notation "record" => Recorded (D := datum ∘ T) (low := track ∘ T)
local notation "pay" i:max o:max => Pays (D := datum ∘ T) (low := track ∘ T)
  (high := fun _ _ ↦ Uret) (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o)
local notation "extraAt" i:max o:max => Auxiliary (D := datum ∘ T) (low := track ∘ T)
  (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o)
local notation "good" X:max => ((Layer.output X) ∈ fullPaths hQ W s p b ∧
  (Layer.input X) ∈ fullPaths hQ W s p b)
local notation "finiteH" t:max => LegAt (datum t) (track t) Aret
  (Lret chordStart) (Lret chordStart) Uret (roundClock forward t) (side forward) (side forward)
local notation "outK" => LegAt (Kfirst.family.data bfirst) Lret Aret
  (Lret chordStart) (Lret chordFinish) Uret (single forward) (side forward) (side (!forward))
local notation "backK" => LegAt (Ksecond.family.data bsecond) Lrev Aret
  (Lrev chordStart) (Lrev chordFinish) Uret (single (!forward)) (side (!forward)) (side forward)
local notation "endA" e:max => EndAt Aret (Lend e) Uret (side (if e then !forward else forward))

theorem record_extra
    (he : edge ∉ s) (hT : ∀ n, 0 ≤ T n)
    {input output : Start}
    (u : ∀ n, sol (T n) input output) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {δ χ : ℝ} {σ : ℕ → ℕ} {a' : ℕ → ℝ} {m : Bool}
    (hr : Region (T ∘ σ) a' m)
    (hx : (extraAt input output) u Bret δ B χ (fun _ ↦ Aret) Lend σ a') :
    ∃ X : Level, (endA m) X ∧ good X ∧ (record) u δ σ a' X ∧
      (pay input output) u χ σ a' := by
  obtain ⟨hpay,b',Z,v,ha,hp⟩ := hx
  have hh := autonomous_reading hQ W s p b Kfirst Ksecond bfirst bsecond c
    (T := T ∘ σ) (fun n ↦ hT (σ n)) hr
  have hl : Lend b' = Lend m := by
    obtain ⟨n,h₀,h₁⟩ := ((ha {(0,0)} isCompact_singleton).and (hh {(0,0)} isCompact_singleton)).exists
    exact (h₀ _ (mem_singleton _)).2.symm.trans (h₁ _ (mem_singleton _)).2
  rw [hl] at hp
  obtain ⟨o,i,w,hw⟩ := finish_window hQ W s p b Kfirst Ksecond bfirst bsecond c
    (T := T) u hB (end_fill hQ W s p b Kfirst m)
    (selectedMoving_autonomous hQ W s he p b forward Kfirst m) rfl hp
  let r := side (if m then !forward else forward)
  exact ⟨bundle w (fun _ ↦ r) r r,⟨o,i,w,rfl⟩,
    ⟨mem_fullPaths hQ W s p b forward m o,mem_fullPaths hQ W s p b forward m i⟩,
    record_bundle u hp w hw _ _ _,hpay⟩

end JainFirst.Unconditional.MovingEndInverse

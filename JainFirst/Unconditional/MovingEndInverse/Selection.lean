module

public import JainFirst.Unconditional.MovingEndInverse.Bounded
public import JainFirst.Unconditional.MovingEndInverse.Diverging
public import JainFirst.Unconditional.MovingHomotopyLevels.Graph

/-! Every bounded-energy sequence admits a single matched extraction. -/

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

local notation "levels" i:max o:max => Levels (D := datum ∘ T) (low := track ∘ T)
  (x := fun _ ↦ Subtype.val i) (y := fun _ ↦ Subtype.val o)

local notation "original" i:max o:max => OriginalList hQ W s p b Kfirst Ksecond bfirst bsecond c
  (input := i) (output := o)
local notation "found" i:max o:max => HasList hQ W s p b Kfirst Ksecond bfirst bsecond c
  (input := i) (output := o)

theorem length_subsequence (hT : ∀ n, 0 ≤ T n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ t, Tendsto (T ∘ σ) atTop (𝓝 t)) ∨ Tendsto (T ∘ σ) atTop atTop) := by
  by_cases h : BddAbove (range T)
  · obtain ⟨B,hB⟩ := h
    obtain ⟨t,_,σ,hσ,ht⟩ := (isCompact_Icc (a := 0) (b := B)).tendsto_subseq
      (show ∀ n, T n ∈ Icc 0 B from fun n ↦ ⟨hT n,hB (mem_range_self n)⟩)
    exact ⟨σ,hσ,Or.inl ⟨t,ht⟩⟩
  have hf (m : ℕ) : ∃ᶠ n in atTop, (m:ℝ) ≤ T n := by
    by_contra hn
    obtain ⟨n,hs⟩ := eventually_atTop.1 (not_frequently.1 hn)
    obtain ⟨b,hb⟩ := ((Set.finite_Iic n).image T).bddAbove
    apply h
    refine ⟨max (m:ℝ) b,?_⟩
    rintro _ ⟨j,rfl⟩
    rcases le_total n j with hl|hl
    · exact (le_of_not_ge (hs j hl)).trans (le_max_left _ _)
    exact (hb (mem_image_of_mem T hl)).trans (le_max_right _ _)
  obtain ⟨σ,hσ,hs⟩ := extraction_forall_of_frequently hf
  exact ⟨σ,hσ,Or.inr (tendsto_atTop_mono hs tendsto_natCast_atTop_atTop)⟩

theorem selected_list
    (he : edge ∉ s) (hT : ∀ n, 0 ≤ T n)
    {input output : Start}
    (u : ∀ n, sol (T n) input output) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      HasList hQ W s p b Kfirst Ksecond bfirst bsecond c (T := T ∘ τ) (input := input) (output := output)
        (fun n ↦ u (τ n)) := by
  obtain ⟨δ,hδ,χ,hχ,h⟩ := selected_moving_levels hQ W s p b Kfirst Ksecond bfirst bsecond c he
  obtain ⟨τ,hτ,ht⟩ := length_subsequence hT
  have ht' : ∀ n, 0 ≤ (T ∘ τ) n := fun n ↦ hT _
  have hb : ∀ n, (u (τ n)).energy ≤ B := fun n ↦ hB _
  have H := h _ ht' (input := input) (output := output) (fun n ↦ u (τ n)) hb
  refine ⟨τ,hτ,?_⟩
  rcases ht with ⟨t,ht⟩|ht
  · exact finite_list hQ W s p b Kfirst Ksecond bfirst bsecond c he ht' (input := input)
      (output := output) (fun n ↦ u (τ n)) hb hδ hχ ht (H.1 t ht)
  exact split_list hQ W s p b Kfirst Ksecond bfirst bsecond c he ht' (input := input)
    (output := output) (fun n ↦ u (τ n)) hb hδ hχ ht (H.2 ht)

end JainFirst.Unconditional.MovingEndInverse

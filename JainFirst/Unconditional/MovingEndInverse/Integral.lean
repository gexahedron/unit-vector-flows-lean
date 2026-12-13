module

public import JainFirst.Unconditional.MovingEndInverse.Lists
public import JainFirst.Unconditional.MovingEndInverse.Path
public import JainFirst.Unconditional.MovingEndInverse.Link
public import JainFirst.Unconditional.MovingHomotopyLevels.Graph

/-! Evaluate the moving transition integral on this very list, including its
actual clock, punctures and full chord paths. -/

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

open Floer.FixedTransition
local notation "area" => collaredArea (tracePlane RD) (WB).outgoingProfile (WB).incomingProfile

theorem linked_list
    {n : ℕ} (X : Fin (n+1) → Level)
    {input output : Start} (u : ∀ m, sol (T m) input output)
    {δ χ : ℝ} {σ : ℕ → ℕ} {q : Fin (n+1) → ℕ → ℝ}
    (h : (original input output) X u δ χ σ q) :
    Linked X (side forward) := by
  rcases h.2.2.2.2 with ⟨_,j,_,_,_,⟨hc,ha⟩,_⟩|⟨j,k,_,_,_,hjk,hj,hk,ha⟩
  · exact linked_single hc.labels fun i hi ↦ (ha i hi).labels
  exact linked_split hjk hj.labels hk.labels fun i hi hi' ↦ (ha i hi hi').labels

theorem integral_of_list (hT : ∀ m, 0 ≤ T m)
    {n : ℕ} (X : Fin (n+1) → Level)
    {input output : Start} (u : ∀ m, sol (T m) input output)
    {δ χ : ℝ} {σ : ℕ → ℕ} {q : Fin (n+1) → ℕ → ℝ}
    (h : (original input output) X u δ χ σ q) :
    Tendsto (fun m ↦ (u (σ m)).energy -
      (area) (roundClock forward (T (σ m))) (u (σ m))) atTop
      (𝓝 (∑ i, ((X i).strip.energy - (area) (X i).clock (X i).strip))) := by
  obtain ⟨_,hm,_,hr,hs⟩ := h
  obtain ⟨path,hi,ho,w,hw,heq⟩ := hm.strips (tracePlane RD) (WB).outgoingProfile (WB).incomingProfile
  have H := selected_moving_transition_integral hQ W s p b Kfirst Ksecond bfirst bsecond c
    (T := T ∘ σ) (fun m ↦ hT _) (input := input) (output := output) (fun m ↦ u (σ m))
  simp_rw [← heq]
  refine H (n+1) (fun i ↦ (X i).data) (fun i ↦ (X i).clock)
    (lo := fun i ↦ (X i).lower) (hi := fun i ↦ (X i).upper) path hi ho w ?_
  rcases hs with ⟨t,j,_,ht,hq,⟨hc,ha⟩,_⟩|⟨j,k,ht,hj,hk,hjk,hf,hs,ha⟩
  · obtain ⟨Z,hz,_⟩ := hr j
    refine .inl ⟨t,j,ht,hc.coefficients.1,hc.coefficients.2,fun i hi ↦ (ha i hi).flat,
      Z,Z.finite_toSet,?_⟩
    intro z h₁ h₂
    rw [hw]
    simpa only [hq,Prod.mk_zero_zero,add_zero] using hz.values.tendsto_at ⟨h₁,h₂⟩
  obtain ⟨Z,hz,_⟩ := hr j
  obtain ⟨Y,hy,_⟩ := hr k
  refine .inr ⟨j,k,hjk,ht,hf.coefficients.1,hf.coefficients.2,hs.coefficients.1,
    hs.coefficients.2,?_,Z,Y,Z.finite_toSet,Y.finite_toSet,?_,?_⟩
  · intro i hi hi'
    rw [label_rest forward hi hi',label_middle forward hi hi']
    exact (ha i hi hi').flat
  · intro z h₁ h₂
    rw [hw]
    simpa only [hj,Function.comp_apply] using hz.values.tendsto_at ⟨h₁,h₂⟩
  intro z h₁ h₂
  rw [hw]
  simpa only [hk,Function.comp_apply] using hy.values.tendsto_at ⟨h₁,h₂⟩

end JainFirst.Unconditional.MovingEndInverse

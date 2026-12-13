module

public import JainFirst.Unconditional.MovingEndInverse.Lists
public import JainFirst.Unconditional.MovingEndInverse.ReadExtra
public import JainFirst.Unconditional.MovingHomotopyLevels.Graph

/-! Complete and match every level when the lengths have a finite limit. -/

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

theorem finite_list
    (he : edge ∉ s) (hT : ∀ n, 0 ≤ T n)
    {input output : Start}
    (u : ∀ n, sol (T n) input output) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {δ χ t : ℝ} (hδ : 0 < δ) (hχ : 0 < χ) (ht : Tendsto T atTop (𝓝 t))
    (h : (levels input output) u Bret δ B χ (fun _ ↦ Aret) Lend
      (fun (_ : Unit) _ ↦ 0) (fun _ ↦ datum t)
      (fun _ r ↦ track t (stripParameter r))) :
    (found input output) u := by
  obtain ⟨N,n,F,e,hq,hE,hinc,hdiv⟩ := ordered_nonempty h
  let j := e.symm (.inl ())
  let q (i : Fin (n+1)) := F.all (e i)
  have heq : e j = .inl () := e.apply_symm_apply _
  have hj : ∀ m, q j m = 0 := by simp [q,heq,Extra.all]
  have hl := ht.comp F.mono.tendsto_atTop
  have ht₀ := ge_of_tendsto ht (Eventually.of_forall hT)
  have H (i : Fin (n+1)) :
      ∃ X : Level, good X ∧ (record) u δ F.seq (q i) X ∧
        (i = j → (finiteH t) X) ∧
        (i ≠ j → (endA false) X ∧ (pay input output) u χ F.seq (q i)) := by
    by_cases hi : i = j
    · subst i
      obtain ⟨Z,v,hv⟩ := hq ()
      obtain ⟨X,hx,hg,hr⟩ := record_finite hQ W s p b Kfirst Ksecond bfirst bsecond c
        he (input := input) (output := output) u hB ht₀ hv
      refine ⟨X,hg,?_,fun _ ↦ hx,fun hn ↦ (hn rfl).elim⟩
      rw [show q j = fun _ ↦ 0 from funext hj]
      exact hr
    have ha : (extraAt input output) u Bret δ B χ (fun _ ↦ Aret) Lend F.seq (q i) := by
      unfold q
      cases h' : e i with
      | inl z => exact (hi (e.injective (h'.trans heq.symm))).elim
      | inr k => exact F.profile k
    have hR' := finite_region (a := q) hdiv hl hj hi
    obtain ⟨X,hx,hg,hr,hp⟩ := record_extra hQ W s p b Kfirst Ksecond bfirst bsecond c
      he hT (input := input) (output := output) u hB hR' ha
    exact ⟨X,hg,hr,fun h' ↦ (hi h').elim,fun _ ↦ ⟨hx,hp⟩⟩
  choose X hg hr hx ha using H
  have hn := full_paths_between hQ W s p b Kfirst Ksecond bfirst bsecond c
    he hT (input := input) (output := output) u hB F e hE (selects_finite ht)
  have hm := fits_of_observed u F.seq q hinc hdiv (finite_fullPaths hQ W s p b he)
    (mem_fullPaths hQ W s p b forward false output) (mem_fullPaths hQ W s p b forward false input)
    hn X hg (fun i ↦ (hr i).observed)
  exact ⟨δ,χ,hδ,hχ,n,X,F.seq,q,hn,F.mono,hm,hdiv,hr,
    .inl ⟨t,j,ht₀,hl,hj,⟨hx j rfl,fun i hi ↦ (ha i hi).1⟩,fun i hi ↦ (ha i hi).2⟩⟩

end JainFirst.Unconditional.MovingEndInverse

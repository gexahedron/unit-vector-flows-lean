module

public import JainFirst.Unconditional.MovingEndInverse.ReadFar
public import JainFirst.Unconditional.MovingCompositionCoverage.Exhaust
public import JainFirst.Unconditional.MovingCompositionCoverage.Density
import all JainFirst.Pairwise.NativeRelativeContinuationMovingRelative

public import JainFirst.Unconditional.MovingEndInverse.Paths
public import JainFirst.Unconditional.MovingEndInverse.Between
public import JainFirst.Unconditional.MovingEndInverse.Constant
public import JainFirst.Unconditional.MovingEndInverse.Further
public import JainFirst.Unconditional.MovingEndInverse.Finish
public import JainFirst.Unconditional.ContinuationChordMatching.Paper
public import JainFirst.Unconditional.MovingHomotopyLevels.Graph

/-! For a finite interior limit the central and escaping windows exhaust the energy. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingEndCoverage
open JainFirst.Unconditional.MovingEndInverse JainFirst.Unconditional.MovingCompositionCoverage
  JainFirst.Unconditional.ContinuationLimitUniqueness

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


theorem near_ends (he : edge ∉ s) (hT : ∀ n, 0 ≤ T n)
    {t : ℝ} (ht : Tendsto T atTop (𝓝 t))
    {input output i o x y : Start}
    (v : ∀ n, sol (T n) input output)
    (w : sol t i o) (u : Strip Aret x y)
    (d : ℕ → ℝ) (hd : Tendsto (fun n ↦ |d n|) atTop atTop)
    (hc : SmoothReading (I := Iret) (fun n ↦ (v n).map) (fun _ ↦ 0) w.map)
    (ha : SmoothReading (I := Iret) (fun n ↦ (v n).map) d u.map)
    (henergy : Tendsto (fun n ↦ (v n).energy) atTop (𝓝 (w.energy + u.toContinuation.energy))) :
    ∀ ε > 0, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ r : ℝ,
      B ≤ |r| → B ≤ |r-d n| → ∃ p' ∈ fullPaths hQ W s p b, dist (slice (v n) r) p' < ε := by
  let centres (j : Bool) (n : ℕ) := if j then d n else 0
  have hsel : Selects T centres := by
    intro σ hσ q hq
    exact selects_finite ht σ hσ q (fun _ ↦ hq false)
  have hsep : ∀ j k, j ≠ k → Tendsto (fun n ↦ |centres j n - centres k n|) atTop atTop := by
    rintro (_|_) (_|_) h <;> try exact (h rfl).elim
    · simpa only [centres,Bool.false_eq_true,↓reduceIte,zero_sub,abs_neg] using hd
    · simpa only [centres,Bool.false_eq_true,↓reduceIte,sub_zero] using hd
  let e : Bool → R2 → ℝ
    | false => continuationDensity (datum t) w.map
    | true => continuationDensity (ContinuationData.ofStripData Aret) u.map
  have hi : ∀ k, IntegrableOn (e k) Floer.closedStrip := by
    rintro (_|_)
    · exact continuationDensity_integrable_closed w
    · exact continuationDensity_integrable_closed u.toContinuation
  have hj : ∀ k, ∀ q ∈ Floer.openStrip,
      Tendsto (fun n ↦ continuationDensity (datum (T n)) (v n).map
        (q+(centres k n,0))) atTop (𝓝 (e k q)) := by
    intro k q hq
    cases k
    · refine density_of_reading (D := datum ∘ T) (low := track ∘ T)
        (x := fun _ ↦ input.val) (y := fun _ ↦ output.val)
        v w hc hq (Eventually.of_forall fun n z ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [translatedData_sameComplexStructure,translatedData_sameComplexStructure]
      rw [show ((0,0) : R2) = 0 from rfl,add_zero]
    · refine density_of_reading (D := datum ∘ T) (low := track ∘ T)
        (x := fun _ ↦ input.val) (y := fun _ ↦ output.val)
        v u.toContinuation ha hq (Eventually.of_forall fun n z ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [translatedData_sameComplexStructure]
      change (ContinuationData.ofStripData Aret).complexStructure.tangentEndomorphism
        ((q.1 + d n,q.2 + 0),z) = _
      rw [add_zero,NativeRelativeContinuation.ofStripData_structure Aret,
        NativeRelativeContinuation.ofStripData_structure Aret q]
  have hE := two_exhaust (D := datum ∘ T) (lower := track ∘ T)
    (x := input.val) (y := output.val) v centres hsep hi hj (by
      rw [show (∫ q in Floer.closedStrip, e false q) = w.energy from continuation_integral_closed_eq_energy w,
          show (∫ q in Floer.closedStrip, e true q) = u.toContinuation.energy from
            continuation_integral_closed_eq_energy u.toContinuation]
      exact henergy)
  obtain ⟨B,hB⟩ := henergy.bddAbove_range
  have hn := full_paths_between hQ W s p b Kfirst Ksecond bfirst bsecond c he hT
    (input := input) (output := output) v (B := B) (fun n ↦ hB (mem_range_self n))
    (two_centres centres) two_index hE hsel
  intro ε hε
  obtain ⟨r,hr⟩ := hn ε hε
  refine ⟨r,?_⟩
  filter_upwards [hr] with n hn' q h₁ h₂
  apply hn' q
  rintro (_|_)
  · change r ≤ |q-0|
    rwa [sub_zero]
  · exact h₂

end JainFirst.Unconditional.MovingEndCoverage

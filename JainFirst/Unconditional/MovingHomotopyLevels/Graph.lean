module

public import JainFirst.Unconditional.MovingHomotopyLevels.Uniform
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity
import all JainFirst.StripCompactnessRescaling

/-! Bounded-energy extraction for the two original moving homotopies.
The result holds for all native solutions, hence on each of the required
fixed-state-index strata, with the constants chosen before the sequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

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

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

set_option quotPrecheck false
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "Lend" => (fun b' : Bool ↦ Lret (if b' then chordFinish else chordStart))
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

open Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving

variable
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef upper hUpper WB a forward
local notation "Lrev" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a (!forward)

variable {T : ℕ → ℝ}

/-- Keep exactly the prescribed centre at finite neck, or both comparison
centres at infinite neck, regardless of stationarity. Every extra centre
must pay from the original solution on the final common subsequence. -/
theorem selected_moving_levels (he : edge ∉ s) :
    ∃ δ > 0, ∃ χ > 0,
    ∀ (T : ℕ → ℝ), (∀ n, 0 ≤ T n) →
    ∀ {input output : HamiltonianChord Aret (Lret chordStart) Uret}
      (u : ∀ n, ContinuationStrip (datum (T n)) (track (T n)) (fun _ ↦ Uret)
        input.val output.val) {B : ℝ}, (∀ n, (u n).energy ≤ B) →
    (∀ t, Tendsto T atTop (𝓝 t) →
      Levels (D := datum ∘ T) (low := track ∘ T) (x := fun _ ↦ input.val)
        (y := fun _ ↦ output.val) u Bret δ B χ (fun _ ↦ Aret) Lend
        (fun (_ : Unit) _ ↦ 0) (fun _ ↦ datum t)
        (fun _ r ↦ track t (stripParameter r))) ∧
    (Tendsto T atTop atTop →
      Levels (D := datum ∘ T) (low := track ∘ T) (x := fun _ ↦ input.val)
        (y := fun _ ↦ output.val) u Bret δ B χ (fun _ ↦ Aret) Lend
        (transition T) (fun i ↦ if i then Ksecond.family.data bsecond else Kfirst.family.data bfirst)
        (fun i r ↦ if i then Lrev (stripParameter r) else Lret (stripParameter r))) := by
  obtain ⟨δ,hδ,χ,hχ,h⟩ :=
    uniform_levels hQ W s p b Kfirst Ksecond bfirst bsecond c he
  refine ⟨δ,hδ,χ,hχ,?_⟩
  intro T hT input output u B hB
  constructor
  · intro t ht
    exact h T hT (input := input) (output := output) u hB (J := Unit) (fun _ _ ↦ 0)
      (fun _ ↦ datum t) (fun _ r ↦ track t (stripParameter r)) (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
      (selects_finite ht) (fun _ ↦ finite_reading hQ W s p b Kfirst Ksecond bfirst bsecond c ht)
  intro ht
  refine h T hT (input := input) (output := output) u hB (J := Bool) (transition T)
    (fun i ↦ if i then Ksecond.family.data bsecond else Kfirst.family.data bfirst)
    (fun i r ↦ if i then Lrev (stripParameter r) else Lret (stripParameter r))
    (transitions_separated ht) (selects_transitions T) ?_
  intro i
  cases i
  · exact first_reading hQ W s p b Kfirst Ksecond bfirst bsecond c ht
  exact second_reading hQ W s p b Kfirst Ksecond bfirst bsecond c ht

end JainFirst.Unconditional.MovingHomotopyLevels

module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.Selected
public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative

/-!
# One composition preglue threshold on the full original carrier

The complete index-zero composition carrier is the dependent sum over both
full outer chords, the full middle chord, and the two native zero-index
fibres. Only finiteness of those two continuation fibres is supplied by the
original finite-counts prerequisite. Finiteness of all chord carriers is
proved from the exact retained cylindrical data.

A single threshold works for this entire carrier. The original component
indices are arbitrary supplied functions, so the result applies in particular
to their actual retained indices at the unchanged common weight. The map
construction does not inspect or replace those indices. The relative
homotopy parameter affects the native residual of the same preglue, not
the components or their positions.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : JainFirst.Analysis.HilbertParameters)
  (forward : Bool)

local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "A" => retainedData hQ W p s b
local notation "Track" =>
  NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a
local notation "Upper" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "MiddleChord" =>
  HamiltonianChord A (Track forward chordFinish) Upper
local notation "OuterChord" =>
  HamiltonianChord A (Track forward chordStart) Upper

/-- Finiteness of the full intermediate chord carrier, for either round-trip
direction and every proper stage, including the empty stage. -/
theorem middleChords_finite (he : edge ∉ s) : Finite MiddleChord := by
  cases forward
  · have hp : movingProfile WB false chordFinish = (WB).outgoingProfile := by
      funext r
      unfold movingProfile
      rw [movingBoundaryClock_chordFinish]
      simp [PlanarGraphContinuation.height]
    rw [NativeCylindricalSelectedComparison.movingLowerTrack, hp, upperBrane_support]
    exact retainedData_outgoing_chords_finite hQ W s p b
  · have hp : movingProfile WB true chordFinish = (WB).incomingProfile := by
      funext r
      unfold movingProfile
      rw [movingBoundaryClock_chordFinish]
      change (WB).outgoingProfile r + 1 * ((WB).incomingProfile r - (WB).outgoingProfile r) =
        (WB).incomingProfile r
      ring
    rw [NativeCylindricalSelectedComparison.movingLowerTrack, hp, upperBrane_support]
    exact retainedData_incoming_chords_finite hQ W s p b he

/-- The full outer chord carrier is finite at the same retained datum. -/
theorem outerChords_finite (he : edge ∉ s) : Finite OuterChord := by
  have h := middleChords_finite hQ W s p b (!forward) he
  rwa [movingTrack_opposite_finish G edge hRef upper hUpper WB a forward] at h

variable
  (Kleft : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kright : NativeCylindricalSelectedComparison.Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (cLeft cRight : Λ)

local notation "Left" z:max x:max =>
  ContinuationStrip (Kleft.family.data cLeft) (Track forward) (fun _ ↦ Upper)
    (Subtype.val z) (Subtype.val x)
local notation "Right" y:max z:max =>
  ContinuationStrip (Kright.family.data cRight) (Track (!forward)) (fun _ ↦ Upper)
    (Subtype.val y) (Subtype.val z)

-- Keep captured section variables explicit in variable-command types.
variable
  (leftIndex : ∀
    (x : HamiltonianChord (retainedData hQ W p s b)
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
        (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
      (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)))
    (z : HamiltonianChord (retainedData hQ W p s b)
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
        (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish)
      (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))),
    JainFirst.Floer.ContinuationStrip (Kleft.family.data cLeft)
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
        (NativeCylindricalAdmissible.bufferedWindow W) a forward)
      (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))
      (Subtype.val z) (Subtype.val x) → ℤ)
  (rightIndex : ∀
    (y : HamiltonianChord (retainedData hQ W p s b)
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
        (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart)
      (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)))
    (z : HamiltonianChord (retainedData hQ W p s b)
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
        (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish)
      (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))),
    JainFirst.Floer.ContinuationStrip (Kright.family.data cRight)
      (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
        (NativeCylindricalAdmissible.bufferedWindow W) a (!forward))
      (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))
      (Subtype.val y) (Subtype.val z) → ℤ)

/-- Every original index-zero composition pair, across all complete
outer and intermediate chords. This is the entire zero-locus carrier,
not a finite sample of pairs. -/
abbrev FullZeroIndexPairs :=
  Σ x : OuterChord, Σ y : OuterChord, Σ z : MiddleChord,
    {u : Left z x // leftIndex x z u = 0} ×
    {v : Right y z // rightIndex y z v = 0}


/-- Forgetting the two index proofs retains the identical middle chord
and original native component maps. -/
def fullZeroIndexPair (q : (FullZeroIndexPairs hQ W s p b forward Kleft Kright cLeft cRight leftIndex rightIndex)) :
    MatchedPair hQ W s p b forward Kleft Kright cLeft cRight q.1 q.2.1 :=
  ⟨q.2.2.1, ⟨q.2.2.2.1.val, q.2.2.2.2.val⟩⟩

/-- The original finite-counts premise and already proved complete chord
finiteness give finiteness of the entire composition-pair carrier. -/
theorem fullZeroIndexPairs_finite (he : edge ∉ s)
    (hLeft : ∀ (x : OuterChord) (z : MiddleChord), Finite {u : Left z x // leftIndex x z u = 0})
    (hRight : ∀ (y : OuterChord) (z : MiddleChord), Finite {v : Right y z // rightIndex y z v = 0}) :
    Finite (FullZeroIndexPairs hQ W s p b forward Kleft Kright cLeft cRight leftIndex rightIndex) := by
  let : Finite OuterChord := outerChords_finite hQ W s p b forward he
  let : Finite MiddleChord := middleChords_finite hQ W s p b forward he
  let : ∀ (x : OuterChord) (z : MiddleChord), Finite {u : Left z x // leftIndex x z u = 0} :=
    hLeft
  let : ∀ (y : OuterChord) (z : MiddleChord), Finite {v : Right y z // rightIndex y z v = 0} :=
    hRight
  unfold FullZeroIndexPairs
  infer_instance

/-- Action continuation-homotopies--composition-preglue. One threshold
precedes every pair in the complete original carrier, both outer chords
included. No datum, component, full chord, index or parameter is reselected. -/
theorem exists_uniformSelectedPreglues (he : edge ∉ s)
    (hLeft : ∀ (x : OuterChord) (z : MiddleChord), Finite {u : Left z x // leftIndex x z u = 0})
    (hRight : ∀ (y : OuterChord) (z : MiddleChord), Finite {v : Right y z // rightIndex y z v = 0}) :
    ∃ τ₀ : ℝ, 2 ≤ τ₀ ∧ ∀ q : (FullZeroIndexPairs hQ W s p b forward Kleft Kright cLeft cRight leftIndex rightIndex), ∀ τ ≥ τ₀,
      SelectedPreglueAt hQ W s p b forward Kleft Kright cLeft cRight he q.1 q.2.1
        (fullZeroIndexPair hQ W s p b forward Kleft Kright cLeft cRight leftIndex rightIndex q) τ := by
  let : Finite (FullZeroIndexPairs hQ W s p b forward Kleft Kright cLeft cRight leftIndex rightIndex) := fullZeroIndexPairs_finite hQ W s p b forward
    Kleft Kright cLeft cRight leftIndex rightIndex he hLeft hRight
  have hPointwise (q : (FullZeroIndexPairs hQ W s p b forward Kleft Kright cLeft cRight leftIndex rightIndex)) :
      ∃ N : ℝ, 2 ≤ N ∧ ∀ τ ≥ N,
        SelectedPreglueAt hQ W s p b forward Kleft Kright cLeft cRight he q.1 q.2.1
          (fullZeroIndexPair hQ W s p b forward Kleft Kright cLeft cRight leftIndex rightIndex q) τ :=
    exists_selectedPreglueAt hQ W s p b forward Kleft Kright cLeft cRight he q.1 q.2.1
      (fullZeroIndexPair hQ W s p b forward Kleft Kright cLeft cRight leftIndex rightIndex q)
  choose N hLower hGood using hPointwise
  obtain ⟨B, hB⟩ := (Set.finite_range N).bddAbove
  refine ⟨max 2 B, le_max_left _ _, ?_⟩
  intro q τ hτ
  exact hGood q τ ((hB (Set.mem_range_self q)).trans ((le_max_right _ _).trans hτ))

/-- The literal fixed splice interval lies in the autonomous middle of
the same original homotopy, for every relative parameter. The perturbation
therefore remains on the two prescribed comparison windows. -/
theorem selectedSplice_exact_middle {τ : ℝ} (hτ : 2 ≤ τ) (c : Λ × Λ) :
    (NativeRelativeContinuationMoving.translatedData
      Kleft.family Kright.family cLeft cRight τ c).ExactOnStripData A (Icc (-1 : ℝ) 1) := by
  apply JainFirst.Unconditional.ContinuationBreakingPreglue.exactOnStripData_mono
    (NativeRelativeContinuationMoving.translatedData_exact_middle
      Kleft.family Kright.family cLeft cRight τ c)
  intro r hr
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- The relative homotopy acts on the native residual of this identical
preglue. It does not replace the two selected components by perturbed
solutions, or add another gluing parameter. -/
theorem selectedPreglue_relative_residual (he : edge ∉ s) (x y : OuterChord)
    (q : MatchedPair hQ W s p b forward Kleft Kright cLeft cRight x y)
    (τ : ℝ) (c : Λ × Λ) (z : ℝ × ℝ) :
    let m := selectedPreglue hQ W s p b forward Kleft Kright cLeft cRight he x y q τ
    continuationNativeResidual
        (NativeRelativeContinuationMoving.translatedData
          Kleft.family Kright.family cLeft cRight τ c) m z =
      continuationNativeResidual
          (NativeRelativeContinuationMoving.data Kleft.family Kright.family cLeft cRight τ) m z +
        NativeRelativeContinuation.relativeScale τ • continuationHamiltonianDirection
          (NativeRelativeContinuationMoving.data Kleft.family Kright.family cLeft cRight τ) m
          (NativeRelativeContinuationMoving.translatedPerturbation Kleft.family Kright.family τ c) z := by
  dsimp only
  exact NativeRelativeContinuationMoving.translatedData_residual
    Kleft.family Kright.family cLeft cRight τ c
    (selectedPreglue hQ W s p b forward Kleft Kright cLeft cRight he x y q τ) z

end JainFirst.Unconditional.HomotopyCompositionPreglue

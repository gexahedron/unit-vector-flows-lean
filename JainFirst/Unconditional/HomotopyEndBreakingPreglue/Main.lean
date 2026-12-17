module

public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Generic
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Paper
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks

/-!
# Literal end-breaking preglues for the retained homotopy

The round trip is autonomous on `s ≤ -T` and `T + 1 ≤ s`. Both of its
boundary tails are the original starting graph, even though its middle
passes through the other test curve. We establish these actual tail
identities and apply the arbitrary-tail pregluing theorem to the SAME
retained cylindrical datum and relative family.

`paperHomotopyEndBreakingPreglues` covers every proper stage, including the
empty stage, either direction of the round trip, all original selected
comparison parameters and every fixed relative parameter. The geometric
construction works for all matched native strips; it therefore covers the
index `-1`/`1` configurations without an extra regularity or index premise.
Only the autonomous component is translated by the original gluing length
`R`. The central continuation component, neck `T`, full chord paths and
relative parameter remain fixed. These are preglues, not corrected solutions.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.HomotopyEndBreakingPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

section Tracks

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {ρ : ℝ} {hρ : 0 < ρ} (W : NativeCylindricalTestWindow hρ) (a : Dart E → Vec3)

omit [Fintype V] in
/-- The whole negative tail, including its endpoint, is the original starting graph. -/
theorem lowerTrack_negative_tail (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (c : ChordInterval)
    (hc : c = chordStart ∨ ∃ r : ℝ, r ≤ -T ∧ c = stripParameter r) :
    lowerTrack G edge hRef upper hUpper W a forward T c =
      movingLowerTrack G edge hRef upper hUpper W a forward chordStart := by
  rcases hc with rfl | ⟨r, hr, rfl⟩
  · exact lowerTrack_chordStart G edge hRef upper hUpper W a forward T
  · have hclock :
        JainFirst.Unconditional.ContinuationData.movingBoundaryClock forward chordStart =
          (if forward then 0 else 1) :=
      JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock_chordStart forward
    unfold lowerTrack movingLowerTrack profile movingProfile
    rw [compactClock_stripParameter, clock_negative_tail hT hr, hclock]
    cases forward <;> simp

omit [Fintype V] in
/-- The whole positive tail returns to that SAME original starting graph. -/
theorem lowerTrack_positive_tail (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (c : ChordInterval)
    (hc : c = chordFinish ∨ ∃ r : ℝ, T + 1 ≤ r ∧ c = stripParameter r) :
    lowerTrack G edge hRef upper hUpper W a forward T c =
      movingLowerTrack G edge hRef upper hUpper W a forward chordStart := by
  rcases hc with rfl | ⟨r, hr, rfl⟩
  · exact lowerTrack_chordFinish G edge hRef upper hUpper W a forward T
  · have hclock :
        JainFirst.Unconditional.ContinuationData.movingBoundaryClock forward chordStart =
          (if forward then 0 else 1) :=
      JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingBoundaryClock_chordStart forward
    unfold lowerTrack movingLowerTrack profile movingProfile
    rw [compactClock_stripParameter, clock_positive_tail hT hr, hclock]
    cases forward <;> simp

end Tracks

section Paper

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {ρ : ℝ} {hρ : 0 < ρ} [Fact (ρ < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hρ edge) (manuscriptUpper_compatible hρ edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hρ edge) (manuscriptUpper_compatible hρ edge) hρ a U Q)
  (W : NativeCylindricalTestWindow hρ)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hρ edge
local notation "hUp" => manuscriptUpper_compatible hρ edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "Amb" => CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)
local notation "MovingModel" => BoundaryCoordinates (Module.finrank ℝ (ℝ × (V → Fin 3 → ℝ)))
local notation "Track" => movingLowerTrack G edge hRef Up hUp WB a
local notation "HomotopyTrack" => lowerTrack G edge hRef Up hUp WB a

/-- Coordinates are chosen once from the original end datum and matched chord.
They do not depend on either strip or either neck parameter. -/
def coordinates (s : Finset E) (p b : Λ) (forward : Bool)
    (Kplus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hρ WB s a
      (retainedData hQ W p s b) forward) (he : edge ∉ s)
    (x : HamiltonianChord (retainedData hQ W p s b) (Track forward chordStart)
      (upperBrane edge hρ s).support) :
    ChordFlowCoordinates (retainedData hQ W p s b) (Track forward chordStart)
      (upperBrane edge hρ s).support x.val MovingModel :=
  movingCollarCoordinates G φ edge hρ hRef Up hUp WB a (paperEnd hQ)
    (retainedData hQ W p s b)
    (retainedData_hamiltonian_zero hQ W s p b) s he forward chordStart (!forward)
    (track_start_eq G φ edge hρ hRef Up hUp WB a forward Kplus.lower_negative_collar) x

#print axioms coordinates

/-- Actual coefficients and both original tracks on the negative tail of `H_{T,c}`. -/
theorem negativeExactTail (s : Finset E) (p b : Λ) (forward : Bool)
    (Kplus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hρ WB s a
      (retainedData hQ W p s b) forward)
    (Kminus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hρ WB s a
      (retainedData hQ W p s b) (!forward))
    (bplus bminus : Λ) {T : ℝ} (hT : 0 ≤ T) (c : Λ × Λ) :
    NegativeExactTail
      (translatedData Kplus.family Kminus.family bplus bminus T c)
      (HomotopyTrack forward T) (fun _ ↦ (upperBrane edge hρ s).support)
      (retainedData hQ W p s b)
      (Track forward chordStart) (upperBrane edge hρ s).support T := by
  refine ⟨?_, ?_, fun _ _ ↦ rfl⟩
  · exact exactOnStripData_mono
      («A» := Iic (-T) ∪ Ici (T + 1)) (B := Iic (-T))
      (translatedData_exact_tails Kplus.family Kminus.family bplus bminus hT c)
      (fun _ hs ↦ Or.inl hs)
  · exact lowerTrack_negative_tail G edge hRef Up hUp WB a forward hT

/-- The positive tail has the same original autonomous datum and starting brane. -/
theorem positiveExactTail (s : Finset E) (p b : Λ) (forward : Bool)
    (Kplus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hρ WB s a
      (retainedData hQ W p s b) forward)
    (Kminus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hρ WB s a
      (retainedData hQ W p s b) (!forward))
    (bplus bminus : Λ) {T : ℝ} (hT : 0 ≤ T) (c : Λ × Λ) :
    PositiveExactTail
      (translatedData Kplus.family Kminus.family bplus bminus T c)
      (HomotopyTrack forward T) (fun _ ↦ (upperBrane edge hρ s).support)
      (retainedData hQ W p s b)
      (Track forward chordStart) (upperBrane edge hρ s).support T := by
  refine ⟨?_, ?_, fun _ _ ↦ rfl⟩
  · exact exactOnStripData_mono
      («A» := Iic (-T) ∪ Ici (T + 1)) (B := Ici (T + 1))
      (translatedData_exact_tails Kplus.family Kminus.family bplus bminus hT c)
      (fun _ hs ↦ Or.inr hs)
  · exact lowerTrack_positive_tail G edge hRef Up hUp WB a forward hT

/-- Both original end-breaking preglues, for every native matched pair at the
fixed original neck and relative parameter. The certificates are the full
existing physical preglue certificates, with their literal maps and shifts. -/
def PaperHomotopyEndBreakingPreglues (s : Finset E) (p b : Λ) (forward : Bool)
    (Kplus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hρ WB s a
      (retainedData hQ W p s b) forward)
    (Kminus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hρ WB s a
      (retainedData hQ W p s b) (!forward))
    (he : edge ∉ s)
    (bplus bminus : Λ) (T : ℝ) (c : Λ × Λ) : Prop :=
  BreakingPreglues (Wm := MovingModel) (Wp := MovingModel)
    (translatedData Kplus.family Kminus.family bplus bminus T c)
    (HomotopyTrack forward T) (fun _ ↦ (upperBrane edge hρ s).support)
    (retainedData hQ W p s b) (retainedData hQ W p s b)
    (Track forward chordStart) (upperBrane edge hρ s).support
    (Track forward chordStart) (upperBrane edge hρ s).support
    (coordinates hQ W s p b forward Kplus he)
    (coordinates hQ W s p b forward Kplus he)

/-- **Action `continuation-homotopies--end-breaking-preglue`.**
Every fixed retained homotopy member has the literal negative and positive
end-breaking preglues. This includes all proper stages, the empty stage,
both original directions, and in particular the same selected relative
parameter and the index `-1`/`1` configurations of the paper. -/
theorem paperHomotopyEndBreakingPreglues (s : Finset E) (p b : Λ) (forward : Bool)
    (Kplus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hρ WB s a
      (retainedData hQ W p s b) forward)
    (Kminus : NativeCylindricalSelectedComparison.Family G φ edge hRef Up hUp hρ WB s a
      (retainedData hQ W p s b) (!forward))
    (he : edge ∉ s)
    (bplus bminus : Λ) {T : ℝ} (hT : 0 ≤ T) (c : Λ × Λ) :
    PaperHomotopyEndBreakingPreglues hQ W s p b forward Kplus Kminus he bplus bminus T c := by
  constructor
  · intro input x y w u
    obtain ⟨R₀, _, hR₀⟩ := exists_negativeBreakingPreglueAt_of_tail
      (coordinates hQ W s p b forward Kplus he x) w u T hT
      (negativeExactTail hQ W s p b forward Kplus Kminus bplus bminus hT c)
    exact ⟨R₀, hR₀⟩
  · intro output x y w u
    obtain ⟨R₀, _, hR₀⟩ := exists_positiveBreakingPreglueAt_of_tail
      (coordinates hQ W s p b forward Kplus he x) w u T hT
      (positiveExactTail hQ W s p b forward Kplus Kminus bplus bminus hT c)
    exact ⟨R₀, hR₀⟩

end Paper

end JainFirst.Unconditional.HomotopyEndBreakingPreglue

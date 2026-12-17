module

public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric
public import JainFirst.Unconditional.ContinuationChordEnds.Paper
public import JainFirst.Unconditional.OrderedLevels.Nondegenerate
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseAxes
public import JainFirst.Pairwise.MixedStageCompatibleCoreEnds
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.Cards.Generators2Branes

/-!
# The end classes of the compact continuation problems (roadmap R4c)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`,
agent `cbf-c`).

The eight compact constructors of `PaperContinuation` have three kinds of end data. For each kind
this file gives the nondegenerate end (`NondegenerateEnd`, ClassGeneric.lean) and the rotation flow
of ANY chord-flow coordinates at its chords (`ChordRotationFlow`, FlowRotation.lean), from published
facts only:

* ordinary stages `P.data s`, EVERY stage of every member: branes `graphBranes … vertex` and
  `nativeStageBrane s`, nondegeneracy `OrderedLevels.stageNondegenerate` (base, height and final
  stages); rotation flow by cases — the protected base stage `s = ∅` is the round height of
  `OrdinaryStagePreglue.baseAxes` (`base_height`), a height stage is the round height of the common
  axes (field `height`), the full stage with disjoint final supports has zero Hamiltonian (field
  `final_zero`) — these three cases cover every stage (`stageNondegenerateEnd`,
  `nonempty_stageRotationFlow`);
* compact cylindrical ends `A` with the retained endpoint certificate at index `i` (the physical ends
  `originalHeightData … i` and the selected members `Q.data p i`): branes `graphBranes … vertex` and
  `nativeTraceEndStageBrane … i`, nondegeneracy `cylEnd_nondegeneratePair`; rotation flow of the
  round height `a` (`cylNondegenerateEnd`, `nonempty_heightRotationFlow`);
* final-time frames `chordFinalFrameData A`: the moved lower brane and the trace end brane,
  nondegeneracy `nondegeneratePair_chordFinalFrame` (identity flow = actual flow, zero Hamiltonian);
  rotation flow `1` (`finalNondegenerateEnd`, `nonempty_finalRotationFlow`).
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-! ## Rotation flows -/

section Flows

omit [Fintype V] [DecidableEq E] in
/-- **Rotation flow of a round height datum.** If the Hamiltonian of `A` is the round height
Hamiltonian of the axes `a`, ANY chord-flow coordinates of `A` have a rotation flow. -/
theorem nonempty_heightRotationFlow {L₀ L₁ : Set (Dart E → UnitSphere)}
    {γ : C(ChordInterval, Dart E → UnitSphere)} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : StripData σ} (a : Dart E → Vec3)
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian)
    (C : ChordFlowCoordinates A L₀ L₁ γ W) : Nonempty (ChordRotationFlow C) :=
  ⟨chordRotationFlowOfHeight C a (mixedStageCompatibleCore_chordVectorField a hH)⟩

omit [Fintype V] [DecidableEq E] in
/-- **Rotation flow of a final-time frame** (zero Hamiltonian: the identity). -/
theorem nonempty_finalRotationFlow {L₀ L₁ : Set (Dart E → UnitSphere)}
    {γ : C(ChordInterval, Dart E → UnitSphere)} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : StripData σ)
    (C : ChordFlowCoordinates (chordFinalFrameData A hσ) L₀ L₁ γ W) :
    Nonempty (ChordRotationFlow C) :=
  ⟨chordRotationFlowOfZero C (fun _ _ ↦ rfl)⟩

/-- **Rotation flow at every stage chord.** For every member `P` and EVERY stage `s` (the protected
base stage `s = ∅`, every height stage, and the full stage with disjoint final supports), ANY
chord-flow coordinates of `P.data s` have a rotation flow. -/
theorem nonempty_stageRotationFlow {a : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : Λ}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) {L₀ L₁ : Set (Dart E → UnitSphere)}
    {γ : C(ChordInterval, Dart E → UnitSphere)} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : ChordFlowCoordinates (P.data s) L₀ L₁ γ W) : Nonempty (ChordRotationFlow C) := by
  by_cases h0 : s = ∅
  · subst h0
    exact nonempty_heightRotationFlow (OrdinaryStagePreglue.baseAxes G φ ε)
      (OrdinaryStagePreglue.base_height G φ P) C
  · by_cases hf : s = Finset.univ ∧ FinalDisjoint G
    · obtain ⟨rfl, hd⟩ := hf
      exact ⟨chordRotationFlowOfZero C (P.final_zero hd)⟩
    · exact nonempty_heightRotationFlow a (P.height s ⟨h0, hf⟩) C

end Flows

/-! ## Nondegenerate ends -/

section Ends

/-- **Every stage is nondegenerate for the vertex brane and the stage brane** (the published
`OrderedLevels.stageNondegenerate`, read on the brane presentations). -/
theorem stage_nondegeneratePair {a : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : Λ}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) :
    NondegeneratePair (I₀ := (B₀).model) (I₁ := (nativeStageBrane s).model) (P.data s)
      (hσ).isNondegenerate (B₀).embedding (nativeStageBrane s).embedding
      (chordFlow (P.data s) 0) :=
  OrderedLevels.stageNondegenerate G φ a F aL P s

/-- **The nondegenerate end of a stage.** Every stage `s` of every member `P` (base stage
included), with the vertex brane and the stage brane; the upper set may be presented by any set
equal to `edgeStage s`. -/
def stageNondegenerateEnd {a : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : Λ}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) {L₁ : Set Mₛ} (hL₁ : edgeStage s = L₁) :
    NondegenerateEnd (P.data s) G.vertexConstraint L₁ where
  low := B₀
  high := nativeStageBrane s
  low_boundaryless := ContinuationChordEnds.vertexBrane_boundaryless (G := G) (φ := φ)
  high_boundaryless := ContinuationChordEnds.stageBrane_boundaryless (E := E) s
  low_manifold := ContinuationChordEnds.vertexBrane_isManifold (G := G) (φ := φ)
  high_manifold := ContinuationChordEnds.stageBrane_isManifold (E := E) s
  low_support := ContinuationChordEnds.vertexBrane_support_eq
  high_support := (nativeStageBrane_support s).trans hL₁
  nondegenerate := stage_nondegeneratePair G φ P s

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (edge : E)

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i

/-- **The nondegenerate end of a compact cylindrical end datum** `A` with the retained endpoint
certificate at index `i` (vertex brane and trace end brane `i`). -/
def cylNondegenerateEnd (A : StripData σ) (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) A
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR small edge i)) :
    NondegenerateEnd A G.vertexConstraint (Y i).support where
  low := B₀
  high := Y i
  low_boundaryless := ContinuationChordEnds.vertexBrane_boundaryless (G := G) (φ := φ)
  high_boundaryless := ContinuationChordEnds.traceBrane_boundaryless (hR := hR) (edge := edge) i
  low_manifold := ContinuationChordEnds.vertexBrane_isManifold (G := G) (φ := φ)
  high_manifold := ContinuationChordEnds.traceBrane_isManifold (hR := hR) (edge := edge) i
  low_support := ContinuationChordEnds.vertexBrane_support_eq
  high_support := rfl
  nondegenerate := cylEnd_nondegeneratePair G φ hR small edge A i hEnd

/-- **The nondegenerate end of a final-time frame** `chordFinalFrameData A` of a compact
cylindrical end datum with the retained certificate at index `i`: the moved lower brane
`chordFinalLowerBrane A (vertex brane)` and the trace end brane `i`. -/
def finalNondegenerateEnd (A : StripData σ) (i : Finset E × Bool)
    (hEnd : NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) A
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR small edge i)) :
    NondegenerateEnd (chordFinalFrameData A hσ) (chordFinalLower A G.vertexConstraint)
      (Y i).support where
  low := ContinuationWeight.chordFinalLowerBrane A B₀
  high := Y i
  low_boundaryless := ContinuationChordEnds.vertexBrane_boundaryless (G := G) (φ := φ)
  high_boundaryless := ContinuationChordEnds.traceBrane_boundaryless (hR := hR) (edge := edge) i
  low_manifold := ContinuationChordEnds.vertexBrane_isManifold (G := G) (φ := φ)
  high_manifold := ContinuationChordEnds.traceBrane_isManifold (hR := hR) (edge := edge) i
  low_support := by
    rw [ContinuationWeight.chordFinalLowerBrane_support,
      ContinuationChordEnds.vertexBrane_support_eq]
  high_support := rfl
  nondegenerate := nondegeneratePair_chordFlow_of_zero hσ _ (fun _ _ ↦ rfl)
    (ContinuationWeight.nondegeneratePair_chordFinalFrame A hσ B₀ (Y i)
      (cylEnd_nondegeneratePair G φ hR small edge A i hEnd))

end Ends

end JainFirst.Unconditional.ContinuationBreakingFrames

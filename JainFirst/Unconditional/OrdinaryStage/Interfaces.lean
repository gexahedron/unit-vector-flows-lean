module

public import JainFirst.Pairwise.GraphVertexProductData
public import JainFirst.Pairwise.TrineKleinHilbertHeightFamily
public import JainFirst.Pairwise.MixedStageCompatibleCoreEnds
public import JainFirst.Pairwise.HamiltonianImageStripData
public import JainFirst.Floer.RoundDiscHamiltonianTransportBrane
public import JainFirst.HamiltonianBubbleTransport
public import JainFirst.Floer.V4.Cards.GeneratorsNondegenerate

/-!
# Ordinary stage data: objects and statements (no proofs)

Blueprint node `ordinary-stage-data` and its actions `--round-boundary-data`,
`--transported-boundary-data`, `--chord-finiteness`. Manuscript: paragraph "Fixed boundary
structures" (`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, 740–811) and the proof of
`thm:intersection` (3126–3185).

The node is formalized as a class of coherent stage families. A member `P` gives, for every stage
`s : Finset E`, the Floer datum `P.data s : StripData (sphereProductForm (Dart E))` of the pair
`(G.vertexConstraint, edgeStage s)`. The class is indexed by

* one height axis family `a`, generic for all stages at once (`GenericHeightAxes`); every proper
  stage uses the Hamiltonian of `mixedStageRoundData a`;
* one selected local packet `F.data aL` (node `varying-vertex-data`); the empty stage is the
  literal vertex product `vertexProductStripData G φ (fun _ ↦ F.data aL)`.

So "the same `P`" means: the same member of the class for the same `a`, `F`, `aL`. This module
selects no member. What the fields fix, and where it comes from:

* the round structure on the two time-boundary slices is the manuscript's requirement (tex 758–763);
* the base stage is fixed completely, interior structure included: it is the manuscript's split
  datum (tex 3158), so regularity there has to come from the local packet, not from a later choice;
* one common height Hamiltonian at the other stages is a strengthening of the manuscript, which
  allows any transverse Hamiltonian perturbation; the existing compatible-core theorems need the
  literal equality;
* the round structure near the chord graphs of *every* stage is not part of the manuscript's stage
  data; it is the exact premise of the existing compatible-core theorems. The neighbourhoods are
  existential, so they may be as small as the later selection likes, but that selection has to prove
  that nonstationary strips leave them.

The interior complex structure of the height stages is free. The later regular selection (node
`mixed-regularity`) has to choose its member inside this class; the member that proves the class
nonempty is round everywhere and is not claimed regular.

Every `def … : Prop` below is a statement; the proofs are in `Selection.lean`, `BaseStage.lean`,
`RoundBoundary.lean`, `Transport.lean`, `ChordFiniteness.lean` and are collected in `Main.lean`.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.OrdinaryStage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "ND" A:max stage:max => NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
  A hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)

/-! ## Stage bookkeeping -/

/-- The final supports are disjoint (the hypothesis of `FiniteCountWitness.finalHamiltonian`). -/
def FinalDisjoint : Prop :=
  ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty

/-- A stage carrying the common height Hamiltonian: not the protected empty stage, and not the
full stage when the final supports are disjoint. -/
def HeightStage (s : Finset E) : Prop :=
  s ≠ ∅ ∧ ¬ (s = Finset.univ ∧ FinalDisjoint G)

/-- One height axis family whose actual time-one endpoint equations are nondegenerate against every
stage brane at once. This is exactly the endpoint certificate produced by the simultaneous selector
`exists_sphereHeight_simultaneous_finite_chords` (node `transverse-test-image`), applied, as in
`exists_mixedStage_nondegenerate_finite_chords`, to the vertex brane and all stage branes. It only
depends on the Hamiltonian of `mixedStageRoundData a`. All stages are required, also the empty and
the full one where a member need not use this Hamiltonian, because the compatible-core theorems
take the reference nondegeneracy and finiteness at every stage. -/
def GenericHeightAxes (a : Dart E → Vec3) : Prop :=
  ∀ stage : Finset E, NondegenerateChordEndpoints (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
    (mixedStageRoundData a) (vertexBraneParam G φ) (nativeStageParam stage)

/-! ## The class of coherent stage families -/

/-- Coherent ordinary-stage families for the height axes `a` and the selected local datum
`F.data aL`. The interior complex structure of the height stages is not constrained. -/
structure OrdinaryStageFamily (a : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) where
  /-- The Floer datum of the stage pair `(G.vertexConstraint, edgeStage s)`. -/
  data : Finset E → StripData σ
  /-- The local first-height parameter is in the range of the local chord classification. -/
  local_pos : 0 < ε
  local_lt_pi : ε < Real.pi
  /-- The common height axes are generic for all stages. -/
  axes_generic : GenericHeightAxes G φ a
  /-- Protected base branch: the literal vertex product of the selected local datum. -/
  base : data ∅ = GraphCoefficients.vertexProductStripData G φ (fun _ ↦ F.data aL)
  /-- Protected final branch: zero Hamiltonian when the final supports are disjoint. -/
  final_zero : FinalDisjoint G → ∀ t x, (data Finset.univ).hamiltonian (t, x) = 0
  /-- Every other stage has the common height Hamiltonian, literally. -/
  height : ∀ s, HeightStage G s → (data s).hamiltonian = (mixedStageRoundData a).hamiltonian
  /-- Fixed boundary structures (tex 740–763): round at both time-boundary slices. The base stage
  is not listed: there the value is a consequence of the local datum. -/
  boundary_round : ∀ s, s ≠ ∅ → ∀ t : ℝ, (t = 0 ∨ t = 1) → ∀ x : Dart E → UnitSphere,
    (data s).complexStructure.tangentEndomorphism (t, x) = (J₀).toEndomorphism x
  /-- Round on open neighbourhoods of the full chord graphs of every stage, the exact premise of
  the compatible-core theorems (`MixedStageCompatibleCoreFredholm.lean:102`,
  `MixedStageRelativeCompatibleCoreSectionIndex.lean:52`). -/
  ends_round : ∀ s, HeightStage G s → ∀ stage : Finset E,
    MixedStageCompatibleCoreRoundEnds G (data s) stage

variable {G φ}

/-! ## Node `ordinary-stage-data`: the class is nonempty -/

variable (G φ) in
/-- The simultaneous height selection (one axis family for all stages). -/
def ExistsGenericHeightAxes : Prop :=
  ∃ a : Dart E → Vec3, GenericHeightAxes G φ a

variable (G φ) in
/-- For generic axes and every local packet the class is nonempty. The premise `Nonempty E` is used
only to separate the empty and the full stage in the witness; the graph endpoint supplies it. It is
not essential: for empty `E` there are no vertices and the fields do not clash. -/
def OrdinaryStageFamilyNonempty : Prop :=
  Nonempty E → ∀ a : Dart E → Vec3, GenericHeightAxes G φ a →
    ∀ {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
      (aL : JainFirst.Analysis.HilbertParameters), 0 < ε → ε < Real.pi →
      Nonempty (OrdinaryStageFamily G φ a F aL)

variable (G φ) in
/-- Action `ordinary-stage-data`. -/
def OrdinaryStageData : Prop :=
  ExistsGenericHeightAxes G φ ∧ OrdinaryStageFamilyNonempty G φ

/-! ## The three sub-actions, for every member and every stage -/

variable (a : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

variable (G φ) in
/-- Action `ordinary-stage-data--round-boundary-data`: the round product structure at both
time-boundary slices of every stage, including the protected base stage. This is the shape of
`NativeInterface.BoundaryStructures` with `J := fun _ ↦ J₀` and of
`RoundGraphRelativeHilbertPair.endTime_round`. -/
def RoundBoundaryData : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (t : ℝ), (t = 0 ∨ t = 1) →
    ∀ x : Dart E → UnitSphere,
      (P.data s).complexStructure.tangentEndomorphism (t, x) = (J₀).toEndomorphism x

variable (G φ) in
/-- Action `ordinary-stage-data--transported-boundary-data` (tex 803–811). In the final-time frame
of the same datum (`chordFinalFrameData`, zero Hamiltonian, lower brane moved to its actual
time-one image `chordFlow (P.data s) 0 1 '' G.vertexConstraint`, upper brane `edgeStage s` fixed),
the boundary structures are the actual Hamiltonian transport `φ₁_* J₀` on the image brane and `J₀`
on the fixed brane. `roundDiscHamiltonianPushACS φ J₀` is the pushed-round structure of the proved
node `round-minimal-disc-charts--pushed-round-structure`, used by
`roundTorusMovingHemisphereDiscEndpointAcceptance_hamiltonianTimeOne`. -/
def TransportedBoundaryData : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (x : Dart E → UnitSphere),
    (chordFinalFrameData (P.data s) hσ).complexStructure.tangentEndomorphism (0, x) =
        (roundDiscHamiltonianPushACS (chordFlowDiffeomorph (P.data s) hσ 0 1) J₀).toEndomorphism x ∧
      (chordFinalFrameData (P.data s) hσ).complexStructure.tangentEndomorphism (1, x) =
        (J₀).toEndomorphism x

variable (G φ) in
/-- Action `ordinary-stage-data--chord-finiteness`: the complete chord carrier of every stage (the
generator type of `StageCounts G s`) is finite. -/
def ChordFiniteness : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E),
    Finite (HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s))

/-! ## Optional corollaries for adjacent nodes (exact consumer shapes) -/

variable (G φ) in
/-- `joint--base-hamiltonian`: the premise `hH` of `GraphNativeCount.lean:27` and
`GraphNativeFiniteCount.lean:33` with `D := fun _ ↦ F.data aL` and constant `c := 0`. -/
def BaseHamiltonian : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (t : ℝ) (x : Dart E → UnitSphere),
    (P.data ∅).hamiltonian (t, x) =
      0 + ∑ v, (TrineReindex.piData (F.data aL)).hamiltonian
        (t, PSS.blockRestrict (PSS.vertexDartEquiv G φ) v x)

variable (G φ) in
/-- `joint--base-complex-structure`: the premise `hJ` of `GraphNativeCount.lean:29` and
`GraphNativeFiniteCount.lean:35` with `D := fun _ ↦ F.data aL`. -/
def BaseComplexStructure : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (t : ℝ) (x : Dart E → UnitSphere)
    (w : TangentSpace (sphereProductModel (Dart E)) x) (v : V) (i : Fin 3),
    (P.data ∅).complexStructure.tangentEndomorphism (t, x) w (PSS.vertexDartEquiv G φ ⟨v, i⟩) =
      (TrineReindex.piData (F.data aL)).complexStructure.tangentEndomorphism
        (t, PSS.blockRestrict (PSS.vertexDartEquiv G φ) v x)
        (fun j ↦ w (PSS.vertexDartEquiv G φ ⟨v, j⟩)) i

variable (G φ) in
/-- `joint--final-hamiltonian`: the field `FiniteCountWitness.finalHamiltonian` for `stage := P`. -/
def FinalHamiltonian : Prop :=
  ∀ P : OrdinaryStageFamily G φ a F aL, FinalDisjoint G →
    ∀ t x, (P.data Finset.univ).hamiltonian (t, x) = 0

variable (G φ) in
/-- `joint--base-nonempty`: the field `FiniteCountWitness.baseNonempty` (its generator type is the
chord carrier of the empty stage). -/
def BaseNonempty : Prop :=
  ∀ P : OrdinaryStageFamily G φ a F aL,
    Nonempty (HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E)))

variable (G φ) in
/-- The exact reference premises `hnd`, `hfinite` of
`exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts` and
`exists_mixedStageRelativeCompatibleCoreSectionIndex_eq_disc` for the axes of the class. -/
def CompatibleCoreReference : Prop :=
  OrdinaryStageFamily G φ a F aL →
    (∀ stage : Finset E, ND (mixedStageRoundData a) stage) ∧
      ∀ stage : Finset E, Finite (mixedStageChord G (mixedStageRoundData a) stage)

variable (G φ) in
/-- Native nondegeneracy of every stage of every member (premise of
`mixedStage_energy_sub_eq_two_pi_mul_graphDegree` and of the spectral weight choice). The base
stage needs a product nondegeneracy lemma that does not exist yet. -/
def StageNondegenerate : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E), ND (P.data s) s

variable (G φ) in
/-- The same transport in the initial-time frame (`chordFlowStraightenedData`, used by the
compatible-core end models and by the boundary-bubble transport of
`HamiltonianBubbleTransport.lean`): `J₀` on the fixed lower brane and the transport of `J₀` on the
moved upper brane `chordFlow (P.data s) 0 1 ⁻¹' edgeStage s`. -/
def InitialFrameTransportedBoundaryData : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E),
    (chordFlowStraightenedData (P.data s) hσ).complexStructure.freezeSmooth 0 = J₀ ∧
      (chordFlowStraightenedData (P.data s) hσ).complexStructure.freezeSmooth 1 =
        roundDiscHamiltonianPushACS (chordFlowDiffeomorph (P.data s) hσ 1 0) J₀

variable (G φ) in
/-- Every stage Hamiltonian of the class is a sum of sphere heights, so its time-one map is a
product rotation and preserves `J₀`: the transported structure is again round. -/
def TransportedStructureRound : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E),
    roundDiscHamiltonianPushACS (chordFlowDiffeomorph (P.data s) hσ 0 1) J₀ = J₀

end JainFirst.Unconditional.OrdinaryStage

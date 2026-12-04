module

public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.Pairwise.MixedStageEndWeights
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
public import JainFirst.Floer.V4.Cards.GeneratorsDisjoint
import all JainFirst.Pairwise.MixedStageEndWeights
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.Cards.GeneratorsDisjoint
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Floer.V4.PairExistence.RoundReference
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Ordinary stage data: selection and nonemptiness (package A)

Blueprint node `ordinary-stage-data`. Manuscript: paragraph "Fixed boundary structures"
(`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, 740–811) and the proof of
`thm:intersection` (3126–3185).

* `existsGenericHeightAxes`: one height axis family whose time-one endpoint equations are
  nondegenerate against the vertex brane and every stage brane at once. This is the simultaneous
  selector `exists_sphereHeight_simultaneous_finite_chords` (node `transverse-test-image`) applied,
  as in `exists_mixedStage_nondegenerate_finite_chords`, to the vertex brane and all stage branes.
* `ordinaryStageWitness`: an explicit member of the class `OrdinaryStageFamily G φ a F aL`. At the
  empty stage it is the literal vertex product of the selected local datum `F.data aL`; at the full
  stage with disjoint final supports it is the zero-Hamiltonian round datum
  `zeroStripHamiltonian (mixedStageRoundData a)` (the disjoint convention of `pairs`); at every other
  stage it is the round height datum `mixedStageRoundData a`.
* `ordinaryStageFamilyNonempty`, `ordinaryStageData`: the class is nonempty, and the action
  `ordinary-stage-data`.
* `compatibleCoreReference`: the reference premises `hnd`, `hfinite` of the compatible-core theorems
  for the axes of the class, from the endpoint genericity of a member.
* `finalHamiltonian`: the field `FiniteCountWitness.finalHamiltonian` for every member.
* `OrdinaryStageFamily.changeInterior`: the class is closed under changing the structure away from
  what the class fixes: a data function agreeing with a member at the empty stage, with the same
  Hamiltonian at every stage, round at the two boundary times off the empty stage and round near
  the chord graphs at the height stages, is again a member (with exactly that data function).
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
local notation "J₀" => potentialProductStructure (Dart E)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "ND" A:max stage:max => NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
  A hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow A 0)

/-! ## The simultaneous height selection -/

include G φ in
/-- The vertex brane and every native stage brane have complementary dimensions in the dart
sphere product. -/
theorem vertexStage_complementary_dimensions (s : Finset E) :
    Module.finrank ℝ (V → Fin 3 → ℝ) +
        Module.finrank ℝ ((s → EuclideanSpace ℝ (Fin 2)) ×
          (StageEquatorDart s → EuclideanSpace ℝ (Fin 1))) =
      Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
  mixedStage_complementary_dimensions G φ s

/-- Node `ordinary-stage-data`, first half: one height axis family, generic for all stages at
once. The certificate is the endpoint nondegeneracy produced by the simultaneous selector of node
`transverse-test-image` for the round reference datum. -/
theorem existsGenericHeightAxes : ExistsGenericHeightAxes G φ := by
  obtain ⟨a, hEnd, -⟩ :=
    exists_sphereHeight_simultaneous_finite_chords (ι := Finset E) (IA := Iᵥ)
      nativeStageModel (roundReferenceStripData (Dart E)) (vertexBraneParam G φ)
      nativeStageParam (contMDiff_vertexBraneParam G φ) contMDiff_nativeStageParam
      (vertexStage_complementary_dimensions G φ)
  exact ⟨a, hEnd⟩

/-! ## The reference premises of the compatible-core theorems -/

/-- Endpoint genericity of the axes gives native nondegeneracy of the round height datum at every
stage. -/
theorem genericHeightAxes_nondegenerate {a : Dart E → Vec3} (ha : GenericHeightAxes G φ a)
    (stage : Finset E) : ND (mixedStageRoundData a) stage :=
  nondegeneratePair_chordFlow (mixedStageRoundData a) hω (vertexBraneParam G φ)
    (nativeStageParam stage) (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
    (nativeStageParam_isLagrangianEmbedding stage)
    (vertexStage_complementary_dimensions G φ stage).symm (ha stage)

/-- Endpoint genericity of the axes gives a finite chord carrier of the round height datum at every
stage (theorem `finite_chords_of_nondegenerate_endpoints` of node `finite-generators`). -/
theorem genericHeightAxes_finite {a : Dart E → Vec3} (ha : GenericHeightAxes G φ a)
    (stage : Finset E) : Finite (mixedStageChord G (mixedStageRoundData a) stage) := by
  have h := finite_chords_of_nondegenerate_endpoints (mixedStageRoundData a) hω
    (vertexBraneParam G φ) (nativeStageParam stage) (contMDiff_vertexBraneParam G φ).continuous
    (contMDiff_nativeStageParam stage).continuous (ha stage)
  rw [range_vertexBraneParam G φ, range_nativeStageParam stage] at h
  exact h

/-- The exact reference premises `hnd`, `hfinite` of
`exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts` and
`exists_mixedStageRelativeCompatibleCoreSectionIndex_eq_disc` for the axes of the class. -/
theorem compatibleCoreReference (a : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) : CompatibleCoreReference G φ a F aL :=
  fun P ↦ ⟨genericHeightAxes_nondegenerate G φ P.axes_generic,
    genericHeightAxes_finite G φ P.axes_generic⟩

/-! ## The final branch -/

/-- `joint--final-hamiltonian`: the final Hamiltonian of every member vanishes identically when the
final supports are disjoint. -/
theorem finalHamiltonian (a : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) : FinalHamiltonian G φ a F aL :=
  fun P ↦ P.final_zero

/-! ## An explicit member -/

/-- The data function of the explicit member: the literal vertex product of the selected local
datum at the empty stage, the zero-Hamiltonian round datum at the full stage when the final supports
are disjoint, and the round height datum `mixedStageRoundData a` at every other stage. -/
def ordinaryStageWitnessData (a : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) (s : Finset E) : StripData σ := by
  classical
  exact if s = ∅ then GraphCoefficients.vertexProductStripData G φ (fun _ ↦ F.data aL)
    else if s = Finset.univ ∧ FinalDisjoint G then zeroStripHamiltonian (mixedStageRoundData a)
    else mixedStageRoundData a

variable (a : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- The empty stage of the explicit member is the literal vertex product. -/
theorem ordinaryStageWitnessData_empty :
    ordinaryStageWitnessData G φ a F aL ∅ =
      GraphCoefficients.vertexProductStripData G φ (fun _ ↦ F.data aL) := by
  unfold ordinaryStageWitnessData
  exact ite_eq_left rfl

/-- With disjoint final supports, the full stage of the explicit member is the zero-Hamiltonian
round datum. The protected split `∅ ≠ univ` needs `Nonempty E`. -/
theorem ordinaryStageWitnessData_final (hE : Nonempty E) (hfin : FinalDisjoint G) :
    ordinaryStageWitnessData G φ a F aL Finset.univ =
      zeroStripHamiltonian (mixedStageRoundData a) := by
  have hne : (Finset.univ : Finset E) ≠ ∅ := Finset.univ_nonempty_iff.mpr hE |>.ne_empty
  unfold ordinaryStageWitnessData
  rw [ite_eq_right hne, ite_eq_left ⟨rfl, hfin⟩]

/-- Every height stage of the explicit member is the round height datum. -/
theorem ordinaryStageWitnessData_height {s : Finset E} (hs : HeightStage G s) :
    ordinaryStageWitnessData G φ a F aL s = mixedStageRoundData a := by
  unfold ordinaryStageWitnessData
  rw [ite_eq_right hs.1, ite_eq_right hs.2]

/-- The round height datum has the constant round product structure. -/
theorem mixedStageRoundData_tangentEndomorphism (t : ℝ) (x : Dart E → UnitSphere) :
    (mixedStageRoundData a).complexStructure.tangentEndomorphism (t, x) =
      (J₀).toEndomorphism x := by
  rfl

/-- The zero-Hamiltonian round datum has the constant round product structure. -/
theorem zeroStripHamiltonian_mixedStageRoundData_tangentEndomorphism (t : ℝ)
    (x : Dart E → UnitSphere) :
    (zeroStripHamiltonian (mixedStageRoundData a)).complexStructure.tangentEndomorphism (t, x) =
      (J₀).toEndomorphism x := by
  rfl

/-- Away from the empty stage the explicit member has the constant round product structure. -/
theorem ordinaryStageWitnessData_tangentEndomorphism {s : Finset E} (hs : s ≠ ∅) (t : ℝ)
    (x : Dart E → UnitSphere) :
    (ordinaryStageWitnessData G φ a F aL s).complexStructure.tangentEndomorphism (t, x) =
      (J₀).toEndomorphism x := by
  classical
  by_cases hfin : s = Finset.univ ∧ FinalDisjoint G
  · have h : ordinaryStageWitnessData G φ a F aL s =
        zeroStripHamiltonian (mixedStageRoundData a) := by
      unfold ordinaryStageWitnessData
      rw [ite_eq_right hs, ite_eq_left hfin]
    rw [h]
    exact zeroStripHamiltonian_mixedStageRoundData_tangentEndomorphism a t x
  · rw [ordinaryStageWitnessData_height G φ a F aL ⟨hs, hfin⟩]
    exact mixedStageRoundData_tangentEndomorphism a t x

/-- The explicit member of the class (PLAN §4 C2), for generic axes and a selected local packet. -/
def ordinaryStageWitness (hE : Nonempty E) (ha : GenericHeightAxes G φ a) (hε : 0 < ε)
    (hπ : ε < Real.pi) : OrdinaryStageFamily G φ a F aL where
  data := ordinaryStageWitnessData G φ a F aL
  local_pos := hε
  local_lt_pi := hπ
  axes_generic := ha
  base := ordinaryStageWitnessData_empty G φ a F aL
  final_zero := fun hfin t x ↦ by
    rw [ordinaryStageWitnessData_final G φ a F aL hE hfin]
    simp [zeroStripHamiltonian]
  height := fun s hs ↦ by rw [ordinaryStageWitnessData_height G φ a F aL hs]
  boundary_round := fun _ hs t _ x ↦ ordinaryStageWitnessData_tangentEndomorphism G φ a F aL hs t x
  ends_round := fun _ hs _ _ ↦
    ⟨univ, isOpen_univ, fun _ _ ↦ mem_univ _, fun z _ ↦
      ordinaryStageWitnessData_tangentEndomorphism G φ a F aL hs.1 z.1 z.2⟩

/-- The data function of the explicit member. -/
theorem ordinaryStageWitness_data (hE : Nonempty E) (ha : GenericHeightAxes G φ a) (hε : 0 < ε)
    (hπ : ε < Real.pi) :
    (ordinaryStageWitness G φ a F aL hE ha hε hπ).data = ordinaryStageWitnessData G φ a F aL :=
  rfl

/-! ## Node `ordinary-stage-data` -/

/-- For generic axes and every selected local packet the class is nonempty. -/
theorem ordinaryStageFamilyNonempty : OrdinaryStageFamilyNonempty G φ := by
  intro hE a ha ε F aL hε hπ
  exact ⟨ordinaryStageWitness G φ a F aL hE ha hε hπ⟩

/-- Action `ordinary-stage-data`. -/
theorem ordinaryStageData : OrdinaryStageData G φ :=
  ⟨existsGenericHeightAxes G φ, ordinaryStageFamilyNonempty G φ⟩

/-! ## Closure of the class under changing the unfixed structure -/

namespace OrdinaryStageFamily

variable {G φ a F aL}

/-- The class is closed under changing what it does not fix. A data function that agrees with a
member at the empty stage, has the same Hamiltonian at every stage, is round at the two
time-boundary slices of every stage other than the empty one, and is round on neighbourhoods of the
chord graphs of every stage at the height stages, is again a member, with exactly this data
function. This is the form in which a later regular selection lands in the class. -/
def changeInterior (P : OrdinaryStageFamily G φ a F aL) (data' : Finset E → StripData σ)
    (hbase : data' ∅ = P.data ∅)
    (hH : ∀ s, (data' s).hamiltonian = (P.data s).hamiltonian)
    (hround : ∀ s, s ≠ ∅ → ∀ t : ℝ, (t = 0 ∨ t = 1) → ∀ x : Dart E → UnitSphere,
      (data' s).complexStructure.tangentEndomorphism (t, x) = (J₀).toEndomorphism x)
    (hends : ∀ s, HeightStage G s → ∀ stage : Finset E,
      MixedStageCompatibleCoreRoundEnds G (data' s) stage) :
    OrdinaryStageFamily G φ a F aL where
  data := data'
  local_pos := P.local_pos
  local_lt_pi := P.local_lt_pi
  axes_generic := P.axes_generic
  base := hbase.trans P.base
  final_zero := fun hfin t x ↦ by
    rw [hH]
    exact P.final_zero hfin t x
  height := fun s hs ↦ (hH s).trans (P.height s hs)
  boundary_round := hround
  ends_round := hends

/-- The member produced by `changeInterior` has exactly the supplied data function. -/
theorem changeInterior_data (P : OrdinaryStageFamily G φ a F aL)
    (data' : Finset E → StripData σ) (hbase : data' ∅ = P.data ∅)
    (hH : ∀ s, (data' s).hamiltonian = (P.data s).hamiltonian)
    (hround : ∀ s, s ≠ ∅ → ∀ t : ℝ, (t = 0 ∨ t = 1) → ∀ x : Dart E → UnitSphere,
      (data' s).complexStructure.tangentEndomorphism (t, x) = (J₀).toEndomorphism x)
    (hends : ∀ s, HeightStage G s → ∀ stage : Finset E,
      MixedStageCompatibleCoreRoundEnds G (data' s) stage) :
    (P.changeInterior data' hbase hH hround hends).data = data' :=
  rfl

/-- Propositional form of `changeInterior`: such a data function is the data function of a member. -/
theorem exists_data_eq_of_changeInterior (P : OrdinaryStageFamily G φ a F aL)
    (data' : Finset E → StripData σ) (hbase : data' ∅ = P.data ∅)
    (hH : ∀ s, (data' s).hamiltonian = (P.data s).hamiltonian)
    (hround : ∀ s, s ≠ ∅ → ∀ t : ℝ, (t = 0 ∨ t = 1) → ∀ x : Dart E → UnitSphere,
      (data' s).complexStructure.tangentEndomorphism (t, x) = (J₀).toEndomorphism x)
    (hends : ∀ s, HeightStage G s → ∀ stage : Finset E,
      MixedStageCompatibleCoreRoundEnds G (data' s) stage) :
    ∃ Q : OrdinaryStageFamily G φ a F aL, Q.data = data' :=
  ⟨P.changeInterior data' hbase hH hround hends, rfl⟩

end OrdinaryStageFamily

end JainFirst.Unconditional.OrdinaryStage

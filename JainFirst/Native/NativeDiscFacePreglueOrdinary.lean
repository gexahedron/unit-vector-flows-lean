module

public import JainFirst.Native.NativeDiscFacePreglueFibre
public import JainFirst.Pairwise.GraphOrdinaryDiscPotential
import all JainFirst.Native.NativeDiscFacePreglueFibre
import all JainFirst.Pairwise.GraphOrdinaryDiscPotential
import all JainFirst.Pairwise.MixedStageDiscClassDifference
import all JainFirst.Unconditional.OrdinaryStage.Interfaces

/-!
# Actual disc-face trial maps for every original ordinary stage

These are the existing vertex/stage Maslov-two evaluation fibres, with the
original full relative classes and round boundary structures of the SAME
ordinary family `P`. The stage is unrestricted, including the protected
empty stage. The input supplies a disc-fibre element, not a preglued map.

The construction needs no new weight or corrected strip. It fixes one
representative of that fibre element before the scale, and uses `P.data s`
itself for the physical Hamiltonian flow. Weighted residual estimates,
class surgery and nonlinear corrections are subsequent obligations.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeDiscFacePreglue

open Floer Floer.V4
open _root_.JainFirst.Pairwise
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The original determinant Maslov character on the selected physical side. -/
def ordinaryFaceMaslov (s : Finset E) (upper : Bool) :
    DiscClass (sideBrane G.vertexConstraint (edgeStage s) upper) → ℤ := by
  cases upper
  · exact fun A ↦ mixedStageDiscMaslov G φ none A
  · exact fun A ↦ mixedStageDiscMaslov G φ (some s) A

variable {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

/-- Both sides of the actual original Maslov-two fibre at a full stage chord. -/
abbrev OrdinaryFaceFibre (s : Finset E) (x : mixedStageChord G (P.data s) s) (upper : Bool) :=
  MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
    (ordinaryFaceMaslov G φ s upper) (sideChordPoint x upper)

/-- The lower case is literally the existing original vertex-disc fibre. -/
theorem ordinaryFaceFibre_lower (s : Finset E) (x : mixedStageChord G (P.data s) s) :
    OrdinaryFaceFibre G φ P s x false =
      MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
        (mixedStageDiscMaslov G φ none) ⟨x.val chordStart, x.property.1⟩ := rfl

/-- The upper case is literally the existing original stage-disc fibre. -/
theorem ordinaryFaceFibre_upper (s : Finset E) (x : mixedStageChord G (P.data s) s) :
    OrdinaryFaceFibre G φ P s x true =
      MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
        (mixedStageDiscMaslov G φ (some s)) ⟨x.val chordFinish, x.property.2.1⟩ := rfl

variable {G φ P} {s : Finset E} {x : mixedStageChord G (P.data s) s} {upper : Bool}

/-- The fixed original representative also satisfies the actual time-boundary
structure of this SAME `P.data s`, including `s = ∅`. -/
theorem ordinaryFibreDisc_physicalHolomorphic (a : OrdinaryFaceFibre G φ P s x upper) :
    (fibreDisc a).disc.IsHolomorphic ((P.data s).complexStructure.freezeSmooth (sideTime upper)) := by
  rw [OrdinaryNativePotentials.boundaryStructure_eq_round G φ axes F aL P s
    (sideTime upper) (by cases upper <;> simp [sideTime])]
  exact fibreDisc_holomorphic a

/-- The actual compactified preglue at this original stage and original fibre. -/
def ordinaryPreglue (a : OrdinaryFaceFibre G φ P s x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    C(ChordInterval × ChordInterval, Dart E → UnitSphere) :=
  fibrePreglue (sphereProductForm_isSymplectic (Dart E)).isNondegenerate a node hε

/-- Every point of the original closed physical strip reads the explicit
insertion of this same marked representative through the same datum's flow. -/
theorem ordinaryPreglue_stripMap (a : OrdinaryFaceFibre G φ P s x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    EqOn (stripMap (ordinaryPreglue a node hε))
      (physicalMap (fibreDisc a) node ε) Floer.closedStrip :=
  fibrePreglue_stripMap (sphereProductForm_isSymplectic (Dart E)).isNondegenerate a node hε

/-- The actual native-square construction retains smooth physical boundaries,
both full original ends, and both original branes, at every positive scale. -/
theorem ordinaryPreglue_geometry (a : OrdinaryFaceFibre G φ P s x upper)
    (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
        (stripMap (ordinaryPreglue a node hε)) Floer.closedStrip ∧
      (∀ t : ChordInterval, ordinaryPreglue a node hε (chordStart, t) = x.val t) ∧
      (∀ t : ChordInterval, ordinaryPreglue a node hε (chordFinish, t) = x.val t) ∧
      (∀ r : ChordInterval, ordinaryPreglue a node hε (r, chordStart) ∈ G.vertexConstraint) ∧
      (∀ r : ChordInterval, ordinaryPreglue a node hε (r, chordFinish) ∈ edgeStage s) :=
  ⟨fibrePreglue_smooth _ a node hε, fibrePreglue_atOutput _ a node hε,
    fibrePreglue_atInput _ a node hε, fibrePreglue_atLower _ a node hε,
    fibrePreglue_atUpper _ a node hε⟩

/-- At every original stage, the inserted class and its Maslov-two tag are unchanged. -/
theorem ordinaryPreglue_discClass (a : OrdinaryFaceFibre G φ P s x upper) :
    (fibreDisc a).disc.relClass = a.1.val ∧
      ordinaryFaceMaslov G φ s upper (fibreDisc a).disc.relClass = 2 :=
  ⟨fibreDisc_class a, fibreDisc_maslov a⟩

end JainFirst.NativeDiscFacePreglue

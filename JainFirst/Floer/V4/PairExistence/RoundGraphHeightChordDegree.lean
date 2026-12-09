module

public import JainFirst.Floer.V4.PairExistence.GraphBraneProductOrientation
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Native.StripAnalysis.StripBoundarySignParity
public import JainFirst.Native.StripAnalysis.StripSymplecticBoundaryDeterminant
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Floer.Strip

/-! Chord parity from the ordered physical symplectic pairing of the oriented graph branes. -/

public noncomputable section

open Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800
set_option maxHeartbeats 5500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "P" => (roundGraphHeightPairData G φ)
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => graphBranes G φ (V2.decoration X)
local notation "σ" => sphereProductForm_isSymplectic D
local notation "ι" => Fin (Fintype.card D)

private theorem graphBraneModel_finrank (a : V2.Label) :
    finrank ℝ (graphBranes G φ a).modelSpace = Fintype.card D := by
  have h := graphBranes_half_dimension G φ a
  have hD : finrank ℝ Fibre = 2 * Fintype.card D := by
    rw [Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  omega

/-- The orientation on an actual graph parametrization, indexed by the common chord half rank. -/
def graphBraneChordOrientation (a : V2.Label) :
    TauCeti.Manifold.Orientation (graphBranes G φ a).model (graphBranes G φ a).carrier ι :=
  (graphBraneProductOrientation G φ a).reindex (finCongr (graphBraneModel_finrank G φ a))

/-- The product orientation at the actual point in the given graph parametrization. -/
def graphBraneChordFibreOrientation (a : V2.Label) (x : (graphBranes G φ a).carrier) :
    Orientation ℝ (TangentSpace (graphBranes G φ a).model x) ι := by
  let : IsManifold (graphBranes G φ a).model ∞ (graphBranes G φ a).carrier :=
    (JainFirst.Floer.V4.graphBranes_valid G φ a).1
  let : IsManifold (graphBranes G φ a).model 1 (graphBranes G φ a).carrier := IsManifold.of_le (n := ∞) (by simp)
  exact (graphBraneChordOrientation G φ a).orientationAt x

/-- A basis with the chosen product orientation on the actual graph brane tangent space. -/
def graphBraneChordPositiveBasis [Nonempty D] (a : V2.Label) (x : (graphBranes G φ a).carrier) :
    Basis ι ℝ (TangentSpace (graphBranes G φ a).model x) := by
  let : Nonempty ι := ⟨⟨0, Fintype.card_pos⟩⟩
  exact (graphBraneChordFibreOrientation G φ a x).someBasis
    (by simp [graphBraneModel_finrank G φ a])

theorem graphBraneChordPositiveBasis_orientation [Nonempty D] (a : V2.Label)
    (x : (graphBranes G φ a).carrier) :
    (graphBraneChordPositiveBasis G φ a x).orientation = graphBraneChordFibreOrientation G φ a x := by
  unfold graphBraneChordPositiveBasis
  exact Orientation.someBasis_orientation _ _

variable (X Y : Option V2.Label)
variable (g : HamiltonianChord (I := sphereProductModel (Dart E))
  (roundGraphHeightPairData G φ X Y) (V2.decoratedLabels G X) (V2.decoratedLabels G Y))

private theorem graphHeightChord_lower_preimage :
    g.val chordStart ∈ range (B X).embedding := by
  rw [← BraneData.support, graphBranes_support]
  exact g.property.1

private theorem graphHeightChord_upper_preimage :
    g.val chordFinish ∈ range (B Y).embedding := by
  rw [← BraneData.support, graphBranes_support]
  exact g.property.2.1

/-- The exact lower preimage of the physical chord. -/
def roundGraphHeightChordLowerParam : (B X).carrier :=
  (graphHeightChord_lower_preimage G φ X Y g).choose

/-- The exact upper preimage of the physical chord. -/
def roundGraphHeightChordUpperParam : (B Y).carrier :=
  (graphHeightChord_upper_preimage G φ X Y g).choose

theorem roundGraphHeightChordLowerParam_image :
    (B X).embedding (roundGraphHeightChordLowerParam G φ X Y g) = g.val chordStart :=
  (graphHeightChord_lower_preimage G φ X Y g).choose_spec

theorem roundGraphHeightChordUpperParam_image :
    (B Y).embedding (roundGraphHeightChordUpperParam G φ X Y g) = g.val chordFinish :=
  (graphHeightChord_upper_preimage G φ X Y g).choose_spec

theorem roundGraphHeightChordParam_flow :
    chordFlow (P X Y) 0 1 ((B X).embedding (roundGraphHeightChordLowerParam G φ X Y g)) =
      (B Y).embedding (roundGraphHeightChordUpperParam G φ X Y g) := by
  rw [roundGraphHeightChordLowerParam_image, roundGraphHeightChordUpperParam_image]
  exact chord_eq_flow (P X Y) (σ).isNondegenerate g chordFinish

/-- The lower physical frame comes from the actual oriented brane differential. -/
def roundGraphHeightChordLowerFrame [Nonempty D] : (ι → ℝ) →ₗ[ℝ] TangentSpace Iₛ (g.val chordStart) :=
  let a := roundGraphHeightChordLowerParam G φ X Y g
  let β := graphBraneChordPositiveBasis G φ (V2.decoration X) a
  (tangentSpaceCast Iₛ ((B X).embedding a) (g.val chordStart)).toLinearMap ∘ₗ
    (mfderiv (B X).model Iₛ (B X).embedding a).toLinearMap ∘ₗ β.equivFun.symm.toLinearMap

/-- The upper physical frame uses the genuine reverse-height-flow embedding at the
same initial chord point. -/
def roundGraphHeightChordUpperFrame [Nonempty D] : (ι → ℝ) →ₗ[ℝ] TangentSpace Iₛ (g.val chordStart) :=
  let b := roundGraphHeightChordUpperParam G φ X Y g
  let β := graphBraneChordPositiveBasis G φ (V2.decoration Y) b
  let F := chordFlow (P X Y) 1 0 ∘ (B Y).embedding
  (tangentSpaceCast Iₛ (F b) (g.val chordStart)).toLinearMap ∘ₗ
    (mfderiv (B Y).model Iₛ F b).toLinearMap ∘ₗ β.equivFun.symm.toLinearMap

/-- The ordered pairing determinant of the two actual oriented chord frames. -/
def roundGraphHeightChordIntersectionDeterminant [Nonempty D] : ℝ :=
  (symplecticBoundaryPairingMatrix ((σ).isNondegenerate.symplecticFormAt (g.val chordStart))
    (roundGraphHeightChordLowerFrame G φ X Y g) (roundGraphHeightChordUpperFrame G φ X Y g)).det

/-- The selected chord grading uses the actual ordered intersection sign.
The empty product has degree zero. -/
def roundGraphHeightChordGeometricDegree : ZMod 2 := by
  classical
  exact if h : Nonempty D then
    letI := h
    orientedIntersectionDegree (roundGraphHeightChordIntersectionDeterminant G φ X Y g)
  else 0

end JainFirst.Floer.V4


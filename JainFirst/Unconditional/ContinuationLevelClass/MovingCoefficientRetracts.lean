module

public import JainFirst.Floer.CompactControlledEmbeddedRetracts
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Actual retractions for the common moving coefficient labels

The lower coefficient label retains the entire planar coordinate and the
original moved vertex support. Its parametrization is the complex plane
times that same moved vertex embedding, with only the ambient product
parentheses changed. The upper label remains the original full trace
times the untouched stage. The existing noncompact tubular construction
therefore supplies square retractions for precisely these two labels in
the actual finite-dimensional ambient inclusion.

Nonempty labels can be read from the original output chord. No compact
target, compact brane, continuation solution, or class-conservation premise
is needed for this geometric construction.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.GraphCoefficients.NativeVertexSupport
open Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalReindex
open Pairwise.NativeCylindricalOriginalEnds Pairwise.CylindricalGraphBraneAttachment
open Pairwise.NativeCylindricalBroken.Characters ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "A" => CylindricalTarget edge
local notation "W" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))

/-- The entire plane times the actual compact moved vertex brane. -/
def coefficientLowerEmbedding (P : StripData (sphereProductForm (Dart E))) :
    SmoothEmbedding ((𝓘(ℝ, ℂ)).prod IV) IA ∞ (ℂ × (V → TrineLevel)) A := by
  let e := (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (M := ℂ) (n := ∞)).prodMap
    (movedLowerEmbedding G φ edge P)
  let a := (Diffeomorph.prodAssocOfModels 𝓘(ℝ, ℂ)
    ((𝓡 2).prod (𝓡 2)) (sphereProductModel RD)
    ℂ (UnitSphere × UnitSphere) (RD → UnitSphere) ∞).symm
  exact SmoothEmbedding.ofIsSmoothEmbedding (a ∘ e)
    (a.isSmoothEmbedding_comp (by simp) e.isSmoothEmbedding)

@[simp] theorem coefficientLowerEmbedding_apply
    (P : StripData (sphereProductForm (Dart E))) (p : ℂ × (V → TrineLevel)) :
    coefficientLowerEmbedding G φ edge P p =
      ((p.1, (movedLowerParam G φ edge P p.2).1),
        (movedLowerParam G φ edge P p.2).2) := by
  simp [coefficientLowerEmbedding]

/-- The planar coordinate is unrestricted, and every original compact
lower point occurs with its unchanged dart coordinates. -/
theorem coefficientLowerEmbedding_range
    (P : StripData (sphereProductForm (Dart E))) :
    range (coefficientLowerEmbedding G φ edge P) =
      {z : A | (z.1.2, z.2) ∈
        compactSupport edge (chordFinalLower P G.vertexConstraint)} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    rw [coefficientLowerEmbedding_apply]
    change movedLowerParam G φ edge P p.2 ∈
      compactSupport edge (chordFinalLower P G.vertexConstraint)
    rw [← movedLowerParam_range G φ edge P]
    exact mem_range_self _
  · intro hz
    have hp : (z.1.2, z.2) ∈ range (movedLowerParam G φ edge P) := by
      rw [movedLowerParam_range G φ edge P]
      exact hz
    obtain ⟨p, hp⟩ := hp
    refine ⟨(z.1.1, p), ?_⟩
    rw [coefficientLowerEmbedding_apply, hp]

variable
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (a : Dart E → Vec3)

/-- The embedding range is the existing common moving coefficient label,
including its original Hamiltonian time-one image. -/
theorem coefficientLowerEmbedding_range_eq_movingCoefficientLower :
    range (coefficientLowerEmbedding G φ edge
      (originalHeightData hRef upper hUpper a (∅, false))) =
      movingCoefficientLower G edge hRef upper hUpper a := by
  rw [coefficientLowerEmbedding_range]
  change {z : A | assemble edge (z.1.2, z.2) ∈
      originalMovedLower G hRef upper hUpper a} =
    originalFullProjection edge ⁻¹'
      (movingCoefficientHeightImage hRef upper hUpper a '' G.vertexConstraint)
  rw [originalMovedLower_eq_coefficientHeightImage]
  rfl

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

include φ in
/-- The actual noncompact target and coefficient labels have tubular
retractions in the original full ambient inclusion. The label witnesses
may be taken from the two ends of the same original output chord. -/
theorem exists_movingCoefficientSquareNeighborhoodRetracts (s : Finset E)
    (hlower : (movingCoefficientLower G edge hRef upper hUpper a).Nonempty)
    (hupper : (upperBrane edge hR s).support.Nonempty) :
    ∃ ret : SquareNeighborhoodRetracts A W
      (movingCoefficientLower G edge hRef upper hUpper a) (upperBrane edge hR s).support,
      ret.embedding = (cobordismFixedBoundary_fullAmbientInclusion RD).toContinuousMap := by
  let j₀ := coefficientLowerEmbedding G φ edge
    (originalHeightData hRef upper hUpper a (∅, false))
  let j₁ := upperEmbedding edge hR s
  have hr₀ : range j₀ = movingCoefficientLower G edge hRef upper hUpper a :=
    coefficientLowerEmbedding_range_eq_movingCoefficientLower G φ edge hRef upper hUpper a
  have hr₁ : range j₁ = (upperBrane edge hR s).support := by
    rw [upperBrane_support]
    exact upperEmbedding_range edge hR s
  let : Nonempty A := ⟨hlower.choose⟩
  let : Nonempty (ℂ × (V → TrineLevel)) :=
    range_nonempty_iff_nonempty.mp (hr₀.symm ▸ hlower)
  let : Nonempty (cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)) :=
    range_nonempty_iff_nonempty.mp (hr₁.symm ▸ hupper)
  have hret := exists_squareNeighborhoodRetracts_of_ambientEmbedding
    (cobordismFixedBoundary_fullAmbientInclusion RD) j₀ j₁
  rw [← hr₀, ← hr₁]
  exact hret

include φ in
/-- Retractions for precisely the fixed labels used by the moving
coefficient view, with no compactness or retraction input left over. -/
theorem nonempty_movingCoefficientSquareNeighborhoodRetracts (s : Finset E)
    (hlower : (movingCoefficientLower G edge hRef upper hUpper a).Nonempty)
    (hupper : (upperBrane edge hR s).support.Nonempty) :
    Nonempty (SquareNeighborhoodRetracts A W
      (movingCoefficientLower G edge hRef upper hUpper a) (upperBrane edge hR s).support) := by
  obtain ⟨ret, _⟩ := exists_movingCoefficientSquareNeighborhoodRetracts
    G φ edge hRef upper hUpper a hR s hlower hupper
  exact ⟨ret⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.nonempty_movingCoefficientSquareNeighborhoodRetracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.nonempty_movingCoefficientSquareNeighborhoodRetracts

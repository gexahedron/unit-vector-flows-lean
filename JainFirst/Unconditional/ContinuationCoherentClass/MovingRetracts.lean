module

public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.Geometry
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Floer.CompactControlledEmbeddedRetracts
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Neighborhood retractions for the original moving coefficient labels

The lower coefficient label already forgets only the planar profile. Its
embedding is the full plane times the original time-one moved vertex brane,
regrouped in the same edge-first target. The upper label is exactly the
original trace brane. Tubular retractions for these actual embeddings provide
the compact-controlled homotopy used in the moving preglue class comparison.
The analytic lower track, equation and native map are unchanged.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCoherentClass

open Floer Floer.V4 NativeInterface.V2 Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment
open Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IP" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IR" => sphereProductModel RD
local notation "IA" => (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) IP) IR)
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "LinearAmbient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))

/-- The actual planar-free product of the original moved vertex embedding.
It is the preexisting lower coefficient support, not an analytic replacement
for the prescribed moving Lagrangian track. -/
def movingCoefficientEmbedding (P : StripData (sphereProductForm (Dart E))) :
    SmoothEmbedding (𝓘(ℝ, ℂ).prod IV) IA ∞ (ℂ × (V → TrineLevel)) Target := by
  let e := (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ)).prodMap
    (movedLowerEmbedding G φ edge P)
  let a := (Diffeomorph.prodAssocOfModels 𝓘(ℝ, ℂ) IP IR
    ℂ (UnitSphere × UnitSphere) (RD → UnitSphere) ∞).symm
  exact SmoothEmbedding.ofIsSmoothEmbedding (a ∘ e)
    (a.isSmoothEmbedding_comp (by simp) e.isSmoothEmbedding)

@[simp] theorem movingCoefficientEmbedding_apply
    (P : StripData (sphereProductForm (Dart E))) (p : ℂ × (V → TrineLevel)) :
    movingCoefficientEmbedding G φ edge P p =
      ((p.1, (movedLowerParam G φ edge P p.2).1),
        (movedLowerParam G φ edge P p.2).2) := by
  simp [movingCoefficientEmbedding]

variable
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (a : Dart E → Vec3)

local notation "P" => originalHeightData hRef upper hUpper a (∅, false)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a

/-- Exact range in the unchanged common coefficient label. -/
theorem movingCoefficientEmbedding_range :
    range (movingCoefficientEmbedding G φ edge P) = Low := by
  have hRange := movedLowerParam_range G φ edge P
  apply Set.ext
  intro z
  constructor
  · rintro ⟨p,rfl⟩
    rw [movingCoefficientEmbedding_apply]
    change (movedLowerParam G φ edge P p.2) ∈
      compactSupport edge (originalMovedLower G hRef upper hUpper a)
    exact hRange ▸ mem_range_self p.2
  · intro hz
    have hz' : (z.1.2,z.2) ∈
        compactSupport edge (chordFinalLower P G.vertexConstraint) := hz
    rw [← hRange] at hz'
    obtain ⟨p,hp⟩ := hz'
    refine ⟨(z.1.1,p), ?_⟩
    rw [movingCoefficientEmbedding_apply, hp]

variable {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)

local notation "High" => (upperBrane edge hR s).support

/-- Closedness of the same original upper coefficient support follows
from properness of its existing complete trace embedding. -/
theorem isClosed_movingCoefficientUpper : IsClosed High := by
  exact (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range

/-- All three neighborhood retractions are constructed from the literal
embeddings. Actual points on the two labels discharge nonemptiness; the
statement does not assume target compactness, Lagrangian geometry of the
coefficient enlargement, or a class-preserving homotopy. -/
theorem nonempty_movingCoefficientRetracts (x₀ : Low) (x₁ : High) :
    Nonempty (SquareNeighborhoodRetracts Target LinearAmbient Low High) := by
  let L := movingCoefficientEmbedding G φ edge P
  let U := (upperBrane edge hR s).embedding
  have hL : range L = Low := movingCoefficientEmbedding_range G φ edge hRef upper hUpper a
  have hU : range U = High := rfl
  obtain ⟨p,hp⟩ := hL.symm ▸ x₀.property
  obtain ⟨q,hq⟩ := hU.symm ▸ x₁.property
  letI : Nonempty (ℂ × (V → TrineLevel)) := ⟨p⟩
  letI : Nonempty (upperBrane edge hR s).carrier := ⟨q⟩
  letI : Nonempty Target := ⟨x₀.val⟩
  letI := upperBrane_isManifold edge hR s
  haveI : (upperBrane edge hR s).model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod
      (nativeStageModel (remainingActive edge s))).Boundaryless
  obtain ⟨retr,_⟩ := exists_squareNeighborhoodRetracts_of_ambientEmbedding
    (cobordismFixedBoundary_fullAmbientInclusion RD) L U
  rw [← hL, ← hU]
  exact ⟨retr⟩

end JainFirst.Unconditional.ContinuationCoherentClass

module

public import JainFirst.ClosedLabelledThomWinding
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
public import JainFirst.Floer.V4.PairExistence.SphereProductTangentSections
import all JainFirst.Floer.V4.PairExistence.SphereProductTangentPlanes
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.TangentDeterminantSection
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame

/-!
# Tangent determinant sections of the actual graph branes

The existing compact brane presentations suffice to construct the sections.
Their carrier embeddings are topological pairs, so no additional smooth
structure on a support subset is required.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {D : Type} [Fintype D]

/-- The actual tangent image of a brane, expressed in the common complex
coordinates at a point of its support. -/
def sphereProductBraneComplexTangentPlane
    (B : BraneData (sphereProductModel D) (D → UnitSphere)) (p : B.support) :
    Submodule ℝ (D → ℂ) :=
  (mfderiv B.model 𝓘(ℝ, D → ℂ)
    (fun q : B.carrier ↦ potentialSphereCoordinates D (B.embedding q)) p.property.choose).range

section Brane

variable (B : BraneData (sphereProductModel D) (D → UnitSphere))
  (hB : B.Valid (sphereProductForm_isSymplectic D).isNondegenerate)

include hB

/-- The chosen support witness changes no physical tangent plane. -/
theorem sphereProductBraneComplexTangentPlane_eq_coordinate_map (p : B.support) :
    sphereProductBraneComplexTangentPlane B p =
      (B.tangent p.property.choose).map
        (sphereProductComplexCoordinateFrame D p.val).toLinearMap := by
  let : IsManifold B.model ∞ B.carrier := hB.1
  have hder := mfderiv_comp p.property.choose
    ((potentialSphereCoordinates D).mdifferentiable (by simp) _)
    (hB.2.1.isImmersion.contMDiff.mdifferentiable (by simp) _)
  change (mfderiv B.model 𝓘(ℝ, D → ℂ)
    ((potentialSphereCoordinates D) ∘ B.embedding) p.property.choose).range = _
  rw [hder, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change mfderiv (sphereProductModel D) 𝓘(ℝ, D → ℂ)
    (potentialSphereCoordinates D) (B.embedding p.property.choose) x = _
  rw [p.property.choose_spec]
  exact (sphereProductComplexCoordinateFrame_apply D p.val x).symm

/-- An actual Lagrangian brane tangent is a real form in the common complex
sphere coordinates. -/
theorem sphereProductBraneComplexTangentPlane_isComplexRealForm (p : B.support) :
    IsComplexRealForm (sphereProductBraneComplexTangentPlane B p) := by
  let : IsManifold B.model ∞ B.carrier := hB.1
  let A := sphereProductComplexCoordinateFrame D p.val
  have hK := (SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp
    hB.2.1.isLagrangianMap p.property.choose).isMaximalTotallyReal_of_compatible
      ((JainFirst.Native.Slice.Block.productStructure_compatible D).compatibleAt
        (B.embedding p.property.choose))
  have he : B.embedding p.property.choose = p.val := p.property.choose_spec
  have hA : (LinearMap.lsmul ℂ (D → ℂ) Complex.I).restrictScalars ℝ ∘ₗ A.toLinearMap =
      A.toLinearMap ∘ₗ
        ((potentialProductStructure D).almostComplexStructureAt
          (B.embedding p.property.choose)).toLinearMap := by
    rw [he]
    apply LinearMap.ext
    intro x
    change Complex.I • A x = A ((potentialProductStructure D).almostComplexStructureAt p.val x)
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact (sphereProductComplexCoordinateFrame_intertwines D p.val x).symm
  rw [sphereProductBraneComplexTangentPlane_eq_coordinate_map B hB p]
  exact (A.toLinearEquiv.isMaximalTotallyReal_map_iff hA).2 hK

/-- The actual embedded carrier as a topological pair. -/
abbrev sphereProductBranePair : TopPair :=
  TopPair.of (A := TopCat.of B.carrier) (X := TopCat.of (D → UnitSphere))
    (TopCat.ofHom ⟨B.embedding, hB.2.1.isImmersion.contMDiff.continuous⟩)
    hB.2.1.isEmbedding

/-- The carrier presentation directly supplies a genuine ambient tangent
section with the prescribed ray on its entire support. -/
theorem exists_sphereProductBraneDeterminantSquareSection :
    ∃ σ : ∀ p : D → UnitSphere,
        (squaredDeterminantCore (sphereProductComplexTangentCore D)).Fiber p,
      Continuous (fun p ↦ (⟨p, σ p⟩ :
        (squaredDeterminantCore (sphereProductComplexTangentCore D)).TotalSpace)) ∧
      ∀ p : B.support, (σ p.val : ℂ) ∈
        determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
          (sphereProductBraneComplexTangentPlane_isComplexRealForm B hB p) := by
  let : IsManifold B.model ∞ B.carrier := hB.1
  have hClosed : Topology.IsClosedEmbedding B.embedding := ⟨hB.2.1.isEmbedding, hB.2.2.isClosed⟩
  let : NormalSpace B.carrier := hClosed.normalSpace
  let : ParacompactSpace B.carrier := hClosed.paracompactSpace
  let : ChartedSpace B.chartSpace (sphereProductBranePair B hB).snd := inferInstanceAs (ChartedSpace B.chartSpace B.carrier)
  let : IsManifold B.model ∞ (sphereProductBranePair B hB).snd := inferInstanceAs (IsManifold B.model ∞ B.carrier)
  let : NormalSpace (sphereProductBranePair B hB).snd := inferInstanceAs (NormalSpace B.carrier)
  let : ParacompactSpace (sphereProductBranePair B hB).snd := inferInstanceAs (ParacompactSpace B.carrier)
  let : NormalSpace (sphereProductBranePair B hB).fst := inferInstanceAs (NormalSpace (D → UnitSphere))
  let : ParacompactSpace (sphereProductBranePair B hB).fst := inferInstanceAs (ParacompactSpace (D → UnitSphere))
  let e : C((sphereProductBranePair B hB).fst, D → OnePoint ℂ) :=
    ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩
  have hReal (y : B.carrier) : IsComplexRealForm
      (show Submodule ℝ (D → ℂ) from (mfderiv B.model 𝓘(ℝ, D → ℂ)
        (fun q : B.carrier ↦ potentialSphereCoordinates D (B.embedding q)) y).range) := by
    let p : B.support := ⟨B.embedding y, ⟨y, rfl⟩⟩
    have hp : p.property.choose = y := hB.2.1.isEmbedding.injective p.property.choose_spec
    have h := sphereProductBraneComplexTangentPlane_isComplexRealForm B hB p
    change IsComplexRealForm (show Submodule ℝ (D → ℂ) from
      (mfderiv B.model 𝓘(ℝ, D → ℂ)
        (fun q : B.carrier ↦ potentialSphereCoordinates D (B.embedding q)) p.property.choose).range) at h
    rw [hp] at h
    exact h
  obtain ⟨σ, hσ, hRay⟩ := exists_tangentDeterminantSquareSection (P := sphereProductBranePair B hB)
    (F := D → ℂ) (J := B.model) e hB.2.2.isClosed
    ((potentialSphereCoordinates D).contMDiff.comp hB.2.1.isImmersion.contMDiff)
    (fun y ↦ ((potentialSphereCoordinates D).mfderiv_diffeomorph_comp_injective_iff
      (K := B.model) (by simp)).2 (hB.2.1.isImmersion.mfderiv_injective (by simp) y))
    hReal (sphereProductComplexRealReference_isComplexRealForm D)
  refine ⟨σ, hσ, fun p ↦ ?_⟩
  have h := hRay p.property.choose
  change (σ (B.embedding p.property.choose) : ℂ) ∈
    determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
      (sphereProductBraneComplexTangentPlane_isComplexRealForm B hB p) at h
  rw [p.property.choose_spec] at h
  exact h

end Brane

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual graph tangent plane on its labelled support. -/
def graphBraneComplexTangentPlane (a : V2.Label) (p : V2.graphLabels G a) :
    Submodule ℝ (Dart E → ℂ) :=
  sphereProductBraneComplexTangentPlane (NativeInterface.V2.graphBranes G φ a)
    ⟨p.val, (graphBranes_support G φ a).symm ▸ p.property⟩

/-- All three actual graph tangent planes are complex real forms. -/
theorem graphBraneComplexTangentPlane_isComplexRealForm
    (a : V2.Label) (p : V2.graphLabels G a) :
    IsComplexRealForm (graphBraneComplexTangentPlane G φ a p) :=
  sphereProductBraneComplexTangentPlane_isComplexRealForm _ (graphBranes_valid G φ a) _

/-- The graph presentations determine continuous ambient sections of the
same squared complex tangent determinant, with their actual tangent rays. -/
theorem exists_graphBraneDeterminantSquareSections :
    ∃ σ : V2.Label → ∀ p : Dart E → UnitSphere,
        (squaredDeterminantCore (sphereProductComplexTangentCore (Dart E))).Fiber p,
      (∀ a, Continuous (fun p ↦ (⟨p, σ a p⟩ :
        (squaredDeterminantCore (sphereProductComplexTangentCore (Dart E))).TotalSpace))) ∧
      ∀ a (p : V2.graphLabels G a), (σ a p.val : ℂ) ∈
        determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm (Dart E))
          (graphBraneComplexTangentPlane_isComplexRealForm G φ a p) := by
  have H (a : V2.Label) := by
    let B := NativeInterface.V2.graphBranes G φ a
    exact exists_sphereProductBraneDeterminantSquareSection B (graphBranes_valid G φ a)
  choose σ hσ hray using H
  exact ⟨σ, hσ, fun a p ↦ hray a ⟨p.val, (graphBranes_support G φ a).symm ▸ p.property⟩⟩

/-- A fixed family of actual tangent determinant sections for the graph labels. -/
def graphBraneDeterminantSection (a : V2.Label) (p : Dart E → UnitSphere) :
    (squaredDeterminantCore (sphereProductComplexTangentCore (Dart E))).Fiber p :=
  (exists_graphBraneDeterminantSquareSections G φ).choose a p

/-- The chosen sections are continuous in the actual common determinant core. -/
theorem continuous_graphBraneDeterminantSection (a : V2.Label) :
    Continuous (fun p ↦ (⟨p, graphBraneDeterminantSection G φ a p⟩ :
      (squaredDeterminantCore (sphereProductComplexTangentCore (Dart E))).TotalSpace)) :=
  (exists_graphBraneDeterminantSquareSections G φ).choose_spec.1 a

/-- Their values lie in the rays of the literal graph-brane tangent planes. -/
theorem graphBraneDeterminantSection_ray (a : V2.Label) (p : V2.graphLabels G a) :
    graphBraneDeterminantSection G φ a p.val ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm (Dart E))
        (graphBraneComplexTangentPlane_isComplexRealForm G φ a p) :=
  (exists_graphBraneDeterminantSquareSections G φ).choose_spec.2 a p

/-- The genuine tangent sections do not vanish on their labelled supports. -/
theorem graphBraneDeterminantSection_ne_zero (a : V2.Label) (p : V2.graphLabels G a) :
    graphBraneDeterminantSection G φ a p.val ≠ 0 :=
  ne_zero_of_mem_determinantSquareRay (graphBraneDeterminantSection_ray G φ a p)

/-- The canonical closed labelled integer determined by the actual graph
tangent sections in the common squared complex tangent determinant. -/
abbrev graphClosedDeterminantMaslov :
    (PolygonClass.boundary (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)).ker →+ ℤ :=
  closedLabelledThomWinding (X := TopCat.of (Dart E → UnitSphere)) (V2.graphLabels G)
    (squaredDeterminantCore (sphereProductComplexTangentCore (Dart E)))
    (graphBraneDeterminantSection G φ) (continuous_graphBraneDeterminantSection G φ)
    (graphBraneDeterminantSection_ne_zero G φ)

end JainFirst.Floer.V4

module

public import JainFirst.Pairwise.NativeCylindricalFactorCoordinates
import all JainFirst.Floer.V4.PairExistence.StripProductTransportComplexFrame

/-!
# Inverse complex tangent transport for the actual selected-edge coordinates

This constructs the inverse transport directly from the derivative of the
inverse holomorphic regrouping, retaining the original determinant cores and
preferred chart conventions on both ambient spaces.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise.NativeCylindricalFactor

open Floer Floer.V4 NativeCylindricalReindex
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)

local notation "D" => Dart E
local notation "RD" => RemainingDart edge
local notation "Fₖ" => (ℂ × ℂ) × (RD → ℂ)
local notation "Yₖ" => RiemannSphereProduct × (RD → OnePoint ℂ)

local instance inverseCoordinateCharts : ChartedSpace Fₖ Yₖ :=
  prodChartedSpace (ℂ × ℂ) RiemannSphereProduct (RD → ℂ) (RD → OnePoint ℂ)

local instance inverseCoordinateManifold : IsManifold 𝓘(ℂ, Fₖ) ∞ Yₖ := by
  rw [modelWithCornersSelf_prod (E := ℂ × ℂ) (F := RD → ℂ)]
  exact IsManifold.prod (I := 𝓘(ℂ, ℂ × ℂ)) (I' := 𝓘(ℂ, RD → ℂ))
    RiemannSphereProduct (RD → OnePoint ℂ)

/-- The actual inverse assembly map on physical sphere points. -/
def edgeAssembly : C(Compact edge, D → UnitSphere) :=
  ⟨assemble edge, (contMDiff_assemble edge).continuous⟩

/-- Fixed complex coordinates commute with inverse physical assembly. -/
theorem edgeAssembly_complex (p : Compact edge) :
    potentialSphereCoordinates D (edgeAssembly edge p) =
      (complexEdgeRegrouping edge).symm (compactComplexCoordinates edge p) := by
  apply (complexEdgeRegrouping edge).injective
  change complexEdgeRegrouping edge (potentialSphereCoordinates D (edgeAssembly edge p)) =
    complexEdgeRegrouping edge ((complexEdgeRegrouping edge).symm (compactComplexCoordinates edge p))
  rw [Diffeomorph.apply_symm_apply, ← edgeCoordinates_complex]
  change compactComplexCoordinates edge (coordinates edge (assemble edge p)) = _
  rw [coordinates_assemble]

/-- The derivative of the inverse holomorphic regrouping in its original
complex tangent models. -/
def edgeTangentUngrouping (p : Compact edge) : Fₖ ≃L[ℂ] (D → ℂ) :=
  (tangentSpaceCastModel 𝓘(ℂ, Fₖ) (compactComplexCoordinates edge p)).symm.trans
    ((((complexEdgeRegrouping edge).symm).mfderivToContinuousLinearEquiv (by simp)
      (compactComplexCoordinates edge p)).trans
      (tangentSpaceCastModel 𝓘(ℂ, D → ℂ)
        ((complexEdgeRegrouping edge).symm (compactComplexCoordinates edge p))))

theorem edgeTangentUngrouping_apply (p : Compact edge) (v : Fₖ) :
    edgeTangentUngrouping edge p v =
      (mfderiv 𝓘(ℂ, Fₖ) 𝓘(ℂ, D → ℂ) (complexEdgeRegrouping edge).symm
        (compactComplexCoordinates edge p) v : D → ℂ) := by
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) v

/-- The inverse derivative is continuous for the actual tangent topology,
including near poles in the complex sphere coordinates. -/
theorem continuous_edgeTangentUngrouping :
    Continuous fun z : (pullbackBundleCore (tangentBundleCore 𝓘(ℂ, Fₖ) Yₖ)
        (compactComplexCoordinates edge)).TotalSpace ↦
      (⟨edgeAssembly edge z.proj, edgeTangentUngrouping edge z.proj z.2⟩ :
        (sphereProductComplexTangentCore D).TotalSpace) := by
  let C := pullbackBundleCore (tangentBundleCore 𝓘(ℂ, Fₖ) Yₖ) (compactComplexCoordinates edge)
  let pbase : C(C.TotalSpace, Compact edge) := ⟨TotalSpace.proj, C.continuous_proj⟩
  have hsource : Continuous fun z : C.TotalSpace ↦
      (⟨compactComplexCoordinates edge z.proj, z.2⟩ : (tangentBundleCore 𝓘(ℂ, Fₖ) Yₖ).TotalSpace) :=
    (continuous_lift_pullbackBundleCore_mk_iff
      (tangentBundleCore 𝓘(ℂ, Fₖ) Yₖ) (compactComplexCoordinates edge) pbase (fun z ↦ z.2)).1 continuous_id
  apply (continuous_lift_pullbackBundleCore_mk_iff
    (tangentBundleCore 𝓘(ℂ, D → ℂ) (D → OnePoint ℂ))
    ⟨potentialSphereCoordinates D, (potentialSphereCoordinates D).continuous⟩
    ((edgeAssembly edge).comp pbase)
    (fun z ↦ edgeTangentUngrouping edge z.proj z.2)).2
  have h := ((complexEdgeRegrouping edge).symm.contMDiff.continuous_tangentMap (by simp)).comp hsource
  refine h.congr fun z ↦ ?_
  simp only [Function.comp_apply, tangentMap]
  apply TotalSpace.ext
  · exact (edgeAssembly_complex edge z.proj).symm
  · exact heq_of_eq (edgeTangentUngrouping_apply edge z.proj z.2).symm

/-- The induced actual inverse complex equivalence on squared determinant
fibres. It covers the prescribed inverse assembly map. -/
def edgeInverseDeterminantFibreEquiv (p : Compact edge) :
    (coordDetCore (F := Fₖ) (compactComplexCoordinates edge)).Fiber p ≃L[ℂ]
      (squaredDeterminantCore (sphereProductComplexTangentCore D)).Fiber (edgeAssembly edge p) :=
  determinantSquareFibreEquiv
    (pullbackBundleCore (tangentBundleCore 𝓘(ℂ, Fₖ) Yₖ) (compactComplexCoordinates edge))
    (sphereProductComplexTangentCore D) (edgeAssembly edge)
    (edgeFibreRegrouping edge).symm (edgeTangentUngrouping edge) p

/-- Continuity of the inverse map in the original squared determinant bundle
topologies. No scalar continuity across unrelated charts is assumed. -/
theorem continuous_edgeInverseDeterminantFibreEquiv :
    Continuous fun z : (coordDetCore (F := Fₖ) (compactComplexCoordinates edge)).TotalSpace ↦
      (⟨edgeAssembly edge z.proj, edgeInverseDeterminantFibreEquiv edge z.proj z.2⟩ :
        (squaredDeterminantCore (sphereProductComplexTangentCore D)).TotalSpace) :=
  continuous_determinantSquareFibreEquiv
    (pullbackBundleCore (tangentBundleCore 𝓘(ℂ, Fₖ) Yₖ) (compactComplexCoordinates edge))
    (sphereProductComplexTangentCore D) (edgeAssembly edge)
    (edgeFibreRegrouping edge).symm (edgeTangentUngrouping edge)
    (continuous_edgeTangentUngrouping edge)

end JainFirst.Pairwise.NativeCylindricalFactor

module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Pairwise.NativeCylindricalTraceMaslovCore
public import JainFirst.Floer.V4.PairExistence.GraphBraneDeterminantSections
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Prod

/-!
# The true upper cobordism tangent in product complex coordinates

The literal analytic upper embedding and the previously checked trace
determinant use the same atlas witness. The derivative in the common
complex coordinates is block diagonal, so the trace contributes its
actual tangent real form, not a homotopic comparison tangent.
-/

public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

local notation "F₃" => (ℂ × (ℂ × ℂ))
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

variable {D : Type} [Fintype D] {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance : ChartedSpace (F₃ × (D → ℂ)) ((ℂ × RiemannSphereProduct) × (D → OnePoint ℂ)) :=
  prodChartedSpace F₃ (ℂ × RiemannSphereProduct) (D → ℂ) (D → OnePoint ℂ)

variable {E₁ H₁ N₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (emb : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))

/-- The actual map in the plane–two-spheres–remaining-spheres complex atlas.
It is the literal upper embedding followed by the product coordinates. -/
def mixedStageCobordismRelativeUpperComplexEmbedding
    (p : cylindricalTrace hR × N₁) : (ℂ × RiemannSphereProduct) × (D → OnePoint ℂ) :=
  (cylindricalTraceRiemannCoordinates (cobordismFixedBoundaryUpperEmbedding hR emb p).1,
    potentialSphereCoordinates D (cobordismFixedBoundaryUpperEmbedding hR emb p).2)

/-- The chosen atlas in the operator and the canonical determinant
constructions is literally the same. -/
theorem mixedStageCobordismRelative_traceAtlas_eq :
    cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8)) =
      cylindricalTraceDeterminantAtlas hR (Fact.out (p := R < 1 / 8)) := rfl

/-- Differentiate the literal upper boundary of the weighted chart. In
the actual complex coordinates its tangent plane is the product of the
geometric cylindrical trace tangent and the remaining brane tangent. -/
theorem mixedStageCobordismRelative_upperComplexTangent_eq
    (p : cylindricalTrace hR × N₁) :
    (mfderiv (ModelWithCorners.prod TraceModel I₁) 𝓘(ℝ, F₃ × (D → ℂ))
      (mixedStageCobordismRelativeUpperComplexEmbedding hR emb) p).range =
      (cylindricalTraceComplexTangentPlane hR (Fact.out (p := R < 1 / 8)) p.1).prod
        (mfderiv I₁ 𝓘(ℝ, D → ℂ) (fun x ↦ potentialSphereCoordinates D (emb x)) p.2).range := by
  let f : cylindricalTrace hR → ℂ × RiemannSphereProduct := fun x ↦
    cylindricalTraceRiemannCoordinates x.val
  let g : N₁ → (D → OnePoint ℂ) := fun x ↦ potentialSphereCoordinates D (emb x)
  have he : mixedStageCobordismRelativeUpperComplexEmbedding hR emb = Prod.map f g := by
    funext x
    simp only [mixedStageCobordismRelativeUpperComplexEmbedding,
      cobordismFixedBoundaryUpperEmbedding_apply, Prod.map, f, g]
  have hf : ContMDiff TraceModel 𝓘(ℝ, F₃) ∞ f :=
    contMDiff_cylindricalTraceRiemannEmbedding hR (Fact.out (p := R < 1 / 8))
  have hg : ContMDiff I₁ 𝓘(ℝ, D → ℂ) ∞ g :=
    (potentialSphereCoordinates D).contMDiff.comp emb.contMDiff
  have hd : (mfderiv (ModelWithCorners.prod TraceModel I₁) 𝓘(ℝ, F₃ × (D → ℂ))
      (Prod.map f g) p : (((ℝ × ℝ) × ℝ) × E₁) →L[ℝ] (F₃ × (D → ℂ))) =
      (mfderiv TraceModel 𝓘(ℝ, F₃) f p.1).prodMap (mfderiv I₁ 𝓘(ℝ, D → ℂ) g p.2) := by
    rw [modelWithCornersSelf_prod (E := F₃) (F := D → ℂ)]
    exact mfderiv_prodMap (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  change (show Submodule ℝ (F₃ × (D → ℂ)) from
    (mfderiv (ModelWithCorners.prod TraceModel I₁) 𝓘(ℝ, F₃ × (D → ℂ))
      (mixedStageCobordismRelativeUpperComplexEmbedding hR emb) p).range) = _
  rw [he, hd]
  change ((mfderiv TraceModel 𝓘(ℝ, F₃) f p.1).toLinearMap.prodMap
    (mfderiv I₁ 𝓘(ℝ, D → ℂ) g p.2).toLinearMap).range = _
  rw [LinearMap.range_prodMap]
  rfl

/-- The upper analytic embedding lands in the true determinant ray
geometry whenever the remaining factor is the specified embedded
Lagrangian, without any bundle identification at infinity. -/
theorem mixedStageCobordismRelative_upperComplexTangent_isRealForm
    (hLag : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁ (emb : N₁ → (D → UnitSphere)))
    (p : cylindricalTrace hR × N₁) :
    IsComplexRealForm (show Submodule ℝ (F₃ × (D → ℂ)) from
      (mfderiv (ModelWithCorners.prod TraceModel I₁) 𝓘(ℝ, F₃ × (D → ℂ))
        (mixedStageCobordismRelativeUpperComplexEmbedding hR emb) p).range) := by
  have hRest : IsComplexRealForm (show Submodule ℝ (D → ℂ) from
      (mfderiv I₁ 𝓘(ℝ, D → ℂ)
        (fun x ↦ potentialSphereCoordinates D (emb x)) p.2).range) := by
    let x := emb p.2
    let a := sphereProductComplexCoordinateFrame D x
    have h := (SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.mp
      hLag p.2).isMaximalTotallyReal_of_compatible
        ((JainFirst.Native.Slice.Block.productStructure_compatible D).compatibleAt x)
    change IsComplexRealForm (show Submodule ℝ (D → ℂ) from (mfderiv I₁ 𝓘(ℝ, D → ℂ)
      (potentialSphereCoordinates D ∘ (emb : N₁ → (D → UnitSphere))) p.2).range)
    rw [mfderiv_comp p.2 ((potentialSphereCoordinates D).mdifferentiable (by simp) _)
      (emb.contMDiff.mdifferentiable (by simp) _), ContinuousLinearMap.toLinearMap_comp,
      LinearMap.range_comp]
    have ha : (mfderiv (sphereProductModel D) 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D) x).toLinearMap
        = a.toLinearMap := by
      apply LinearMap.ext
      intro v
      exact (sphereProductComplexCoordinateFrame_apply D x v).symm
    rw [ha]
    apply (a.toLinearEquiv.isMaximalTotallyReal_map_iff ?_).2 h
    apply LinearMap.ext
    intro v
    change Complex.I • a v = a ((potentialProductStructure D).almostComplexStructureAt x v)
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact (sphereProductComplexCoordinateFrame_intertwines D x v).symm
  rw [mixedStageCobordismRelative_upperComplexTangent_eq]
  exact (cylindricalTraceComplexTangentPlane_isRealForm hR (Fact.out (p := R < 1 / 8))
    p.1).isMaximalTotallyReal_prod hRest

end JainFirst.Pairwise

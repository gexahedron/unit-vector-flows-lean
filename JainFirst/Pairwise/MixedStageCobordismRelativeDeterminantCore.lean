module

public import JainFirst.Pairwise.MixedStageCobordismRelativeProductTangents
public import JainFirst.TangentDeterminantSection
import all JainFirst.Pairwise.NativeCylindricalTraceMaslovCore
import all JainFirst.Pairwise.MixedStageCobordismRelativeProductTangents

/-!
# The common native cobordism determinant line

The ambient complex coordinates use the actual plane, the two round
spheres in the cylindrical trace, and the remaining round sphere product.
An embedded totally real boundary supplies its actual determinant section
in this same core. In particular the literal upper analytic embedding
supplies that section from the actual cylindrical and remaining tangents.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "F₃" => (ℂ × (ℂ × ℂ))
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

variable (D : Type) [Fintype D]
local notation "Xₘ" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Yₘ" => ((ℂ × RiemannSphereProduct) × (D → OnePoint ℂ))
local notation "Fₘ" => (F₃ × (D → ℂ))
local notation "Iₘ" => (ModelWithCorners.prod Iₜ (sphereProductModel D))

local instance : ChartedSpace Fₘ Yₘ :=
  prodChartedSpace F₃ (ℂ × RiemannSphereProduct) (D → ℂ) (D → OnePoint ℂ)

local instance : IsManifold (𝓘(ℂ, Fₘ)) ∞ Yₘ := by
  rw [modelWithCornersSelf_prod (E := F₃) (F := D → ℂ)]
  exact IsManifold.prod (I := 𝓘(ℂ, F₃)) (I' := 𝓘(ℂ, D → ℂ))
    (ℂ × RiemannSphereProduct) (D → OnePoint ℂ)

/-- The literal edge-first ambient product, read in its native holomorphic
charts without changing the order of its physical factors. -/
def mixedStageCobordismRelativeComplexCoordinates : Xₘ ≃ₘ⟮Iₘ, 𝓘(ℝ, Fₘ)⟯ Yₘ where
  toEquiv := traceSphereCoordinates.symm.toEquiv.prodCongr (potentialSphereCoordinates D).toEquiv
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod (E := F₃) (F := D → ℂ)]
    exact traceSphereCoordinates.symm.contMDiff.prodMap (potentialSphereCoordinates D).contMDiff
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod (E := F₃) (F := D → ℂ)]
    exact traceSphereCoordinates.contMDiff.prodMap (potentialSphereCoordinates D).symm.contMDiff

theorem mixedStageCobordismRelativeComplexCoordinates_apply (p : Xₘ) :
    mixedStageCobordismRelativeComplexCoordinates D p =
      (cylindricalTraceRiemannCoordinates p.1, potentialSphereCoordinates D p.2) := by
  unfold cylindricalTraceRiemannCoordinates
  rfl

/-- One compact-Cauchy–Riemann determinant core for both actual labels. -/
def mixedStageCobordismRelativeComplexCore :=
  pullbackBundleCore (tangentBundleCore 𝓘(ℂ, Fₘ) Yₘ)
    (⟨mixedStageCobordismRelativeComplexCoordinates D,
      (mixedStageCobordismRelativeComplexCoordinates D).continuous⟩ : C(Xₘ, Yₘ))

/-- The actual squared complex tangent determinant of the full ambient. -/
abbrev mixedStageCobordismRelativeDeterminantCore :=
  squaredDeterminantCore (mixedStageCobordismRelativeComplexCore D)

/-- The common reference plane for the product complex model. -/
def mixedStageCobordismRelativeReference : Submodule ℝ Fₘ :=
  (trineDiscMaslovLoop 0).prod (sphereProductComplexRealReference D)

theorem mixedStageCobordismRelativeReference_isRealForm :
    IsComplexRealForm (mixedStageCobordismRelativeReference D) :=
  cylindricalTraceDeterminantReference.isMaximalTotallyReal_prod
    (sphereProductComplexRealReference_isComplexRealForm D)

section Embedded

variable {E₀ H₀ N₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  (emb : SmoothEmbedding I₀ (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))

/-- The literal real tangent image of the specified smooth carrier in
the common complex coordinates. -/
def mixedStageCobordismRelativeEmbeddedTangent (p : N₀) : Submodule ℝ Fₘ :=
  (mfderiv I₀ 𝓘(ℝ, Fₘ) (mixedStageCobordismRelativeComplexCoordinates D ∘ emb) p).range

/-- The selected embedded carrier as a topological pair, without choosing
a different smooth atlas on its image. -/
abbrev mixedStageCobordismRelativeEmbeddedPair : TopPair :=
  TopPair.of (A := TopCat.of N₀) (X := TopCat.of Xₘ)
    (TopCat.ofHom (⟨emb, emb.contMDiff.continuous⟩ : C(N₀, Xₘ))) emb.isSmoothEmbedding.isEmbedding

/-- An actual closed embedded real form yields its geometric determinant
ray section on the common complex tangent core. -/
theorem exists_mixedStageCobordismRelativeEmbeddedSection [I₀.Boundaryless]
    (hClosed : IsClosed (range emb))
    (hReal : ∀ p : N₀, IsComplexRealForm (mixedStageCobordismRelativeEmbeddedTangent D emb p)) :
    ∃ sec : ∀ p : Xₘ, (mixedStageCobordismRelativeDeterminantCore D).Fiber p,
      Continuous (fun p ↦ (⟨p, sec p⟩ : (mixedStageCobordismRelativeDeterminantCore D).TotalSpace)) ∧
        ∀ x : N₀, (sec (emb x) : ℂ) ∈
          determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D) (hReal x) := by
  have hc : Topology.IsClosedEmbedding emb := ⟨emb.isSmoothEmbedding.isEmbedding, hClosed⟩
  let : ChartedSpace H₀ (mixedStageCobordismRelativeEmbeddedPair D emb).snd :=
    inferInstanceAs (ChartedSpace H₀ N₀)
  let : IsManifold I₀ ∞ (mixedStageCobordismRelativeEmbeddedPair D emb).snd :=
    inferInstanceAs (IsManifold I₀ ∞ N₀)
  let : NormalSpace (mixedStageCobordismRelativeEmbeddedPair D emb).snd := hc.normalSpace
  let : ParacompactSpace (mixedStageCobordismRelativeEmbeddedPair D emb).snd := hc.paracompactSpace
  let : NormalSpace (mixedStageCobordismRelativeEmbeddedPair D emb).fst := inferInstanceAs (NormalSpace Xₘ)
  let : ParacompactSpace (mixedStageCobordismRelativeEmbeddedPair D emb).fst :=
    inferInstanceAs (ParacompactSpace Xₘ)
  let e : C((mixedStageCobordismRelativeEmbeddedPair D emb).fst, Yₘ) :=
    ⟨mixedStageCobordismRelativeComplexCoordinates D, (mixedStageCobordismRelativeComplexCoordinates D).continuous⟩
  exact exists_tangentDeterminantSquareSection (P := mixedStageCobordismRelativeEmbeddedPair D emb)
    (F := Fₘ) (J := I₀) e hClosed
    ((mixedStageCobordismRelativeComplexCoordinates D).contMDiff.comp emb.contMDiff)
    (fun p ↦ ((mixedStageCobordismRelativeComplexCoordinates D).mfderiv_diffeomorph_comp_injective_iff
      (K := I₀) (by simp)).2 (emb.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) p))
    hReal (mixedStageCobordismRelativeReference_isRealForm D)

end Embedded

section Upper

variable {E₁ H₁ N₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (emb : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

omit [FiniteDimensional ℝ E₁] [I₁.Boundaryless] in
/-- The upper boundary contributes its actual full tangent real form,
with the remaining factors present. -/
theorem mixedStageCobordismRelativeUpperEmbeddedTangent_isRealForm
    (hLag : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁ (emb : N₁ → (D → UnitSphere)))
    (p : cylindricalTrace hR × N₁) :
    IsComplexRealForm
      (mixedStageCobordismRelativeEmbeddedTangent D (cobordismFixedBoundaryUpperEmbedding hR emb) p) := by
  have he : mixedStageCobordismRelativeComplexCoordinates D ∘
      (cobordismFixedBoundaryUpperEmbedding hR emb) =
      mixedStageCobordismRelativeUpperComplexEmbedding hR emb := by
    funext x
    simp only [Function.comp_apply, mixedStageCobordismRelativeComplexCoordinates_apply,
      mixedStageCobordismRelativeUpperComplexEmbedding]
  unfold mixedStageCobordismRelativeEmbeddedTangent
  rw [he]
  exact mixedStageCobordismRelative_upperComplexTangent_isRealForm hR emb hLag p

/-- The literal upper carrier gives a continuous determinant section in
the common, full ambient core. -/
theorem exists_mixedStageCobordismRelativeUpperDeterminantSection
    (hClosed : IsClosed (range emb))
    (hLag : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁ (emb : N₁ → (D → UnitSphere))) :
    ∃ sec : ∀ p : Xₘ, (mixedStageCobordismRelativeDeterminantCore D).Fiber p,
      Continuous (fun p ↦ (⟨p, sec p⟩ : (mixedStageCobordismRelativeDeterminantCore D).TotalSpace)) ∧
        ∀ x : cylindricalTrace hR × N₁, (sec (cobordismFixedBoundaryUpperEmbedding hR emb x) : ℂ) ∈
          determinantSquareRay (mixedStageCobordismRelativeReference_isRealForm D)
            (mixedStageCobordismRelativeUpperEmbeddedTangent_isRealForm D hR emb hLag x) := by
  have hsmall : R < 1 / 8 := Fact.out
  refine exists_mixedStageCobordismRelativeEmbeddedSection D
    (cobordismFixedBoundaryUpperEmbedding hR emb) ?_
    (mixedStageCobordismRelativeUpperEmbeddedTangent_isRealForm D hR emb hLag)
  rw [cobordismFixedBoundaryUpperEmbedding_range]
  exact (isClosed_cylindricalTrace hR (by linarith)).prod hClosed

end Upper

end JainFirst.Pairwise

module

public import JainFirst.DiscAreaClass
public import JainFirst.Floer.V4.Cards.PotentialVertexProduct
import all JainFirst.TrineRelativeArea
import all JainFirst.TrineLagrangian

/-!
# Triangle disc area and vertex-edge potentials

The smooth-disc integration comparison discharges POT2's geometric area premise. In particular,
zero-index product-complex triangle discs are constant and the actual product evaluation
equivalence is unconditional. The source-potential theorem retains only the original boundary
data and weight equations and the independently assigned J0R finiteness input.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The actual integral area of every smooth triangle disc is its relative symplectic area. -/
theorem triangleDisc_area_eq_relativeArea (u : Disc triangleModel triangle) :
    u.area trineProductForm = trineRelativeArea u.relClass := by
  let : ChartedSpace (Fin 3 → ℝ) triangle := trineLevelChartedSpace
  let : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ triangle := trineLevelIsManifold
  let : CompactSpace triangle := trineLevelCompactSpace
  exact DiscAreaComparison.area_eq_relativeArea
    isLagrangianEmbedding_trineLevel.isSmoothEmbedding trineProductForm
    ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    mpullback_trineProductForm_trineLevel u

/-- The disc-area comparison for every actual product-complex holomorphic triangle disc. -/
theorem triangleProduct_area_eq_relativeArea
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) :
    u.val.area trineProductForm = trineRelativeArea u.val.relClass :=
  triangleDisc_area_eq_relativeArea u.val

/-- The integral area of a smooth triangle disc is `π` times its relative Maslov index. -/
theorem triangleDisc_area_eq_pi_mul_maslov (u : Disc triangleModel triangle) :
    u.area trineProductForm = Real.pi * (trineRelativeMaslov u.relClass : ℝ) := by
  rw [triangleDisc_area_eq_relativeArea, trineRelativeArea_eq_pi_mul_maslov]

/-- The actual integral area in each diagonal class is `2π`, as required by J0R compactness. -/
theorem triangleDisc_area_of_diagonalClass (i : Fin 3) (u : Disc triangleModel triangle)
    (hclass : u.relClass = trineDiagonalBasis i) :
    u.area trineProductForm = 2 * Real.pi := by
  rw [triangleDisc_area_eq_relativeArea, hclass, trineRelativeArea_diagonalBasis]

/-- A product-complex triangle disc has zero Maslov index exactly when it is constant. -/
theorem triangleProduct_maslov_zero_iff_constant
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) :
    trineRelativeMaslov u.val.relClass = 0 ↔ ¬ u.val.Nonconstant :=
  triangleProduct_maslov_zero_iff_constant_of_integral_comparison
    triangleProduct_area_eq_relativeArea u

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual vertex-product evaluation equivalence, with no geometric comparison premise. -/
def vertexProductEvaluationEquiv (p : G.vertexConstraint) :
    (Σ v, MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v)) ≃
        MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (vertexMaslov G φ) p :=
  vertexProductEvaluationEquiv_of_integral_comparison G φ
    triangleProduct_area_eq_relativeArea p

/-- The product equivalence has the prescribed insertion class. -/
theorem vertexProductEvaluationEquiv_class (p : G.vertexConstraint) (v : V)
    (u : MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v)) :
    (vertexProductEvaluationEquiv G φ p ⟨v, u⟩).1.val =
      TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) (ModuleCat.of ℤ ℤ) 2
        u.1.val :=
  vertexProductEvaluationEquiv_of_integral_comparison_class G φ
    triangleProduct_area_eq_relativeArea p v u

/-- Finite triangle class fibres give finite global vertex evaluation fibres. -/
theorem finite_vertexProductEvaluationFiber
    (j0R_finite_triangleProduct_evaluationFiber : ∀ (i : Fin 3) (p : triangle),
      Finite (DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) p)) (p : G.vertexConstraint) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (vertexMaslov G φ) p) :=
  finite_vertexProductEvaluationFiber_of_integral_comparison G φ
    triangleProduct_area_eq_relativeArea j0R_finite_triangleProduct_evaluationFiber p

/-- The vertex-edge source potentials vanish, conditional only on the original boundary and
weight data and the independent J0R triangle class-fibre finiteness theorem. -/
theorem vertexEdgePotentialsZero_product
    (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hJV : BoundaryStructureAt D (some .vertex) (potentialProductStructure (Dart E)))
    (hJE : BoundaryStructureAt D (some .edge) (potentialProductStructure (Dart E)))
    (hq : ∀ v, ∑ i : Fin 3, ((q (φ v i).val : K)⁻¹) = 0)
    (j0R_finite_triangleProduct_evaluationFiber : ∀ (i : Fin 3) (p : triangle),
      Finite (DiscEvaluationFiber (L := triangle) triangleProductStructure
        (trineDiagonalBasis i) p)) :
    VertexEdgePotentialsZero G q βV βE D φ :=
  vertexEdgePotentialsZero_product_of_integral_comparison G φ q βV βE D hJV hJE hq
    triangleProduct_area_eq_relativeArea j0R_finite_triangleProduct_evaluationFiber

end JainFirst.Floer.V4

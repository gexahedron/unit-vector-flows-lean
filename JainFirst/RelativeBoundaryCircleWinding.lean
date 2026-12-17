module

public import JainFirst.DiscBoundaryWinding
public import JainFirst.Floer.SimplexEdgeCore
import all JainFirst.Floer.StripClassCore
import all TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Winding of the signed boundary of two squares

For two pairs of circle-valued boundary paths with common endpoints, the
homological winding of their actual signed singular chain is the degree of
their pointwise relative quotient. The signs follow the lower edge of the
first square and the upper edge of the second square in the forward direction.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex TauCeti
open TauCeti.HurewiczOne
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "C₁" => CategoryTheory.Functor.obj (singularChains ℤ) (TopCat.of Circle)

/-- The forward barycentric edge used by the square class is the usual
singular chain of its parametrized path. -/
theorem simplexChain_orientedEdge_eq_pathChain {X : Type} [TopologicalSpace X]
    (a : C(I, X)) :
    Floer.simplexChain (a.comp Floer.orientedEdge) =
      pathChain (X := TopCat.of X) ℤ a := by
  have he : Floer.orientedEdge =
      (StdSimplex.homeomorphI : C(StdSimplex ℝ (Fin 2), I)) := by
    ext t
    exact congrArg Subtype.val (StdSimplex.homeomorphI_apply_eq_mk t).symm
  rw [he]
  rfl

private def pathDifferenceCycle {x y : Circle} (p q : Path x y) :
    cycles₁ (TopCat.of Circle) :=
  ⟨pathChain (X := TopCat.of Circle) ℤ p.toContinuousMap - pathChain (X := TopCat.of Circle) ℤ q.toContinuousMap,
    mem_cycles₁ (by rw [map_sub, singularChains_d_pathChain,
      singularChains_d_pathChain]; simp)⟩

private theorem pathDifferenceCycle_eq_loop {x y : Circle} (p q : Path x y) :
    H₁.mk (X := TopCat.of Circle) (pathDifferenceCycle p q) = loopClass (X := TopCat.of Circle) (p.trans q.symm) := by
  rw [loopClass_def, H₁.mk_eq_mk_iff]
  change pathChain (X := TopCat.of Circle) ℤ p.toContinuousMap - pathChain (X := TopCat.of Circle) ℤ q.toContinuousMap -
      pathChain (X := TopCat.of Circle) ℤ (p.trans q.symm).toContinuousMap ∈ boundaries₁ (TopCat.of Circle)
  have he : pathChain (X := TopCat.of Circle) ℤ p.toContinuousMap -
      pathChain (X := TopCat.of Circle) ℤ q.toContinuousMap - pathChain (X := TopCat.of Circle) ℤ (p.trans q.symm).toContinuousMap =
      (pathChain (X := TopCat.of Circle) ℤ p.toContinuousMap + pathChain (X := TopCat.of Circle) ℤ q.symm.toContinuousMap -
        pathChain (X := TopCat.of Circle) ℤ (p.trans q.symm).toContinuousMap) -
      (pathChain (X := TopCat.of Circle) ℤ q.toContinuousMap + pathChain (X := TopCat.of Circle) ℤ q.symm.toContinuousMap) := by abel
  rw [he]
  exact sub_mem (pathChain_add_sub_trans_mem_boundaries₁ (X := TopCat.of Circle) p q.symm)
    (pathChain_add_symm_mem_boundaries₁ (X := TopCat.of Circle) q)

/-- The relative quotient of four boundary paths is a based loop when the
corresponding paths of the two squares have the same endpoints. -/
def relativeBoundaryCircleLoop (a₀ a₁ b₀ b₁ : C(I, Circle))
    (h₀ : a₀ 0 = b₀ 0 ∧ a₁ 0 = b₁ 0)
    (h₁ : a₀ 1 = b₀ 1 ∧ a₁ 1 = b₁ 1) : Path (1 : Circle) 1 where
  toFun s := a₀ s / a₁ s / b₀ s * b₁ s
  continuous_toFun := by
    simp only [div_eq_mul_inv]
    exact ((a₀.continuous.mul a₁.continuous.inv).mul b₀.continuous.inv).mul b₁.continuous
  source' := by simp [h₀.1, h₀.2, div_eq_mul_inv, mul_comm, mul_left_comm]
  target' := by simp [h₁.1, h₁.2, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The literal signed one-chain of the four horizontal sides. -/
def relativeBoundaryCircleChain (a₀ a₁ b₀ b₁ : C(I, Circle)) : (C₁).X 1 :=
  Floer.simplexChain (a₀.comp Floer.orientedEdge) -
    Floer.simplexChain (a₁.comp Floer.orientedEdge) -
    Floer.simplexChain (b₀.comp Floer.orientedEdge) +
    Floer.simplexChain (b₁.comp Floer.orientedEdge)

/-- Common endpoints make the signed boundary chain a cycle. -/
theorem d_relativeBoundaryCircleChain (a₀ a₁ b₀ b₁ : C(I, Circle))
    (h₀ : a₀ 0 = b₀ 0 ∧ a₁ 0 = b₁ 0)
    (h₁ : a₀ 1 = b₀ 1 ∧ a₁ 1 = b₁ 1) :
    (C₁).d 1 0 (relativeBoundaryCircleChain a₀ a₁ b₀ b₁) = 0 := by
  simp only [relativeBoundaryCircleChain, map_add, map_sub,
    simplexChain_orientedEdge_eq_pathChain, singularChains_d_pathChain,
    h₀.1, h₀.2, h₁.1, h₁.2]
  abel

private theorem degree_signed_paths {x₀ y₀ x₁ y₁ : Circle}
    (a₀ b₀ : Path x₀ y₀) (a₁ b₁ : Path x₁ y₁) (γ : Path (1 : Circle) 1)
    (hγ : ∀ s, γ s = a₀ s / a₁ s / b₀ s * b₁ s) :
    Circle.degree (a₀.trans b₀.symm) - Circle.degree (a₁.trans b₁.symm) =
      Circle.degree γ := by
  have hg := Circle.angleChange_congr γ (((a₀.mul a₁.inv).mul b₀.inv).mul b₁)
    (fun s ↦ by simpa only [Path.mul_apply, Path.inv_apply, div_eq_mul_inv] using hγ s)
  simp only [Circle.angleChange_mul, Circle.angleChange_inv] at hg
  have h₀ := Circle.angleChange_eq_degree_mul (a₀.trans b₀.symm)
  have h₁ := Circle.angleChange_eq_degree_mul (a₁.trans b₁.symm)
  have h₂ := Circle.angleChange_eq_degree_mul γ
  simp only [Circle.angleChange_trans, Circle.angleChange_symm] at h₀ h₁
  have h : ((Circle.degree (a₀.trans b₀.symm) -
      Circle.degree (a₁.trans b₁.symm) : ℤ) : ℝ) * (2 * Real.pi) =
      (Circle.degree γ : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h

/-- Winding of the actual four-path cycle is the degree of its pointwise
quotient. The hypothesis on the cycle specifies its literal singular chain. -/
theorem circleHomologyWinding_signed_paths {x₀ y₀ x₁ y₁ : Circle}
    (a₀ b₀ : Path x₀ y₀) (a₁ b₁ : Path x₁ y₁) (γ : Path (1 : Circle) 1)
    (hγ : ∀ s, γ s = a₀ s / a₁ s / b₀ s * b₁ s)
    (z : (C₁).cycles 1)
    (hz : (C₁).iCycles 1 z = pathChain (X := TopCat.of Circle) ℤ a₀.toContinuousMap -
      pathChain (X := TopCat.of Circle) ℤ a₁.toContinuousMap - pathChain (X := TopCat.of Circle) ℤ b₀.toContinuousMap +
      pathChain (X := TopCat.of Circle) ℤ b₁.toContinuousMap) :
    circleHomologyWinding (((C₁).homologyπ 1).hom z) = Circle.degree γ := by
  let c := pathDifferenceCycle a₀ b₀ - pathDifferenceCycle a₁ b₁
  have hc : ((C₁).iCycles 1).hom z = c.val := by
    rw [show ((C₁).iCycles 1).hom z = (C₁).iCycles 1 z from rfl, hz]
    change pathChain (X := TopCat.of Circle) ℤ a₀.toContinuousMap - pathChain (X := TopCat.of Circle) ℤ a₁.toContinuousMap -
      pathChain (X := TopCat.of Circle) ℤ b₀.toContinuousMap + pathChain (X := TopCat.of Circle) ℤ b₁.toContinuousMap =
      (pathChain (X := TopCat.of Circle) ℤ a₀.toContinuousMap - pathChain (X := TopCat.of Circle) ℤ b₀.toContinuousMap) -
      (pathChain (X := TopCat.of Circle) ℤ a₁.toContinuousMap - pathChain (X := TopCat.of Circle) ℤ b₁.toContinuousMap)
    abel
  have he := H₁AddEquivHomology_mk c z hc
  rw [← he]
  dsimp only [c]
  rw [map_sub, pathDifferenceCycle_eq_loop, pathDifferenceCycle_eq_loop, map_sub, map_sub]
  change circleHomologyWinding (loopSingularHomologyClass (a₀.trans b₀.symm)) -
      circleHomologyWinding (loopSingularHomologyClass (a₁.trans b₁.symm)) = _
  rw [circleHomologyWinding_loopSingularHomologyClass,
    circleHomologyWinding_loopSingularHomologyClass]
  exact degree_signed_paths a₀ b₀ a₁ b₁ γ hγ

/-- The homology class of the literal signed boundary cycle. -/
def relativeBoundaryCircleClass (a₀ a₁ b₀ b₁ : C(I, Circle))
    (h₀ : a₀ 0 = b₀ 0 ∧ a₁ 0 = b₁ 0)
    (h₁ : a₀ 1 = b₀ 1 ∧ a₁ 1 = b₁ 1) : (C₁).homology 1 :=
  ((C₁).homologyπ 1).hom ((C₁).moduleCatCyclesMk
    (relativeBoundaryCircleChain a₀ a₁ b₀ b₁) 0 (by simp)
      (d_relativeBoundaryCircleChain a₀ a₁ b₀ b₁ h₀ h₁))

/-- The actual singular boundary class of two squares has winding equal to
the degree of their relative circle-valued boundary quotient. -/
theorem circleHomologyWinding_relativeBoundaryCircleClass
    (a₀ a₁ b₀ b₁ : C(I, Circle))
    (h₀ : a₀ 0 = b₀ 0 ∧ a₁ 0 = b₁ 0)
    (h₁ : a₀ 1 = b₀ 1 ∧ a₁ 1 = b₁ 1) :
    circleHomologyWinding (relativeBoundaryCircleClass a₀ a₁ b₀ b₁ h₀ h₁) =
      Circle.degree (relativeBoundaryCircleLoop a₀ a₁ b₀ b₁ h₀ h₁) := by
  let p₀ : Path (a₀ 0) (a₀ 1) := ⟨a₀, rfl, rfl⟩
  let q₀ : Path (a₀ 0) (a₀ 1) := ⟨b₀, h₀.1.symm, h₁.1.symm⟩
  let p₁ : Path (a₁ 0) (a₁ 1) := ⟨a₁, rfl, rfl⟩
  let q₁ : Path (a₁ 0) (a₁ 1) := ⟨b₁, h₀.2.symm, h₁.2.symm⟩
  apply circleHomologyWinding_signed_paths p₀ q₀ p₁ q₁
    (relativeBoundaryCircleLoop a₀ a₁ b₀ b₁ h₀ h₁) (fun _ ↦ rfl)
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  simp only [relativeBoundaryCircleChain, simplexChain_orientedEdge_eq_pathChain]
  rfl

end JainFirst

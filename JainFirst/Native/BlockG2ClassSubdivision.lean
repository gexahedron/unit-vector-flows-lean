module

public import JainFirst.Native.BlockG2ClassFilling
public import TauCeti.Topology.UnitInterval.Contractible
import all JainFirst.RelativeEvaluation
import all JainFirst.StripRelativeClassSquare
import all Mathlib.AlgebraicTopology.SingularHomology.Basic
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# The full integral class of square subdivision

The two half-squares and the original square have exactly the same integral
labelled class. Their difference is a closed mapping-cone two-chain in a square
with its two horizontal labels. Contractibility fills the side cycles and then
the ambient cycle. This is the source-chain identity needed for actual strip
concatenation, rather than an additivity rule for assigned class values.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex Set TauCeti
open scoped unitInterval Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

local notation "SI" => unitInterval
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" f => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

/-- The two retained horizontal boundary labels of the universal strip square. -/
abbrev stripSquareLabels : Fin 2 → Set (SI × SI) :=
  Fin.cases (squareEdgeSet 0) (fun _ ↦ squareEdgeSet 1)

private def halfInterval (b : Bool) : C(SI, SI) :=
  if b then ⟨fun s ↦ ⟨((s : ℝ) + 1) / 2,
    by linarith [s.property.1], by linarith [s.property.2]⟩, by fun_prop⟩
  else ⟨fun s ↦ ⟨(s : ℝ) / 2, div_nonneg s.property.1 (by norm_num),
    by linarith [s.property.2]⟩, by fun_prop⟩

private def squareMidpoint : SI := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] private theorem halfInterval_false_zero : halfInterval false 0 = 0 := by
  apply Subtype.ext
  norm_num [halfInterval]

@[simp] private theorem halfInterval_false_one : halfInterval false 1 = squareMidpoint := by
  apply Subtype.ext
  norm_num [halfInterval, squareMidpoint]

@[simp] private theorem halfInterval_true_zero : halfInterval true 0 = squareMidpoint := by
  apply Subtype.ext
  norm_num [halfInterval, squareMidpoint]

@[simp] private theorem halfInterval_true_one : halfInterval true 1 = 1 := by
  apply Subtype.ext
  norm_num [halfInterval]

/-- The actual source inclusion of either half-square. -/
def halfSquare (b : Bool) : C(SI × SI, SI × SI) :=
  (halfInterval b).prodMap (ContinuousMap.id _)

private def halfEdge (b : Bool) (t : SI) : C(squareEdgeSet t, squareEdgeSet t) :=
  ⟨fun x ↦ ⟨(halfInterval b x.val.1, t), rfl⟩,
    (((halfInterval b).continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      continuous_const).subtype_mk _⟩

private def halfChain (b : Bool) := 𝔐 (TopCat.ofHom (halfSquare b))
private def halfEdgeChain (b : Bool) (t : SI) := 𝔐 (TopCat.ofHom (halfEdge b t))
private def edgeInclusion (t : SI) : TopCat.of (squareEdgeSet t) ⟶ TopCat.of (SI × SI) :=
  TopCat.ofHom (ContinuousMap.subtypeVal _)

private abbrev areaChain : (Cₛ (TopCat.of (SI × SI))).X 2 :=
  squareSimplexChain squareLowerTriangle - squareSimplexChain squareUpperTriangle

private abbrev edgeChain (t : SI) : (Cₛ (TopCat.of (squareEdgeSet t))).X 1 :=
  squareSimplexChain (squareEdgePath t)

private abbrev horizontalChain (t : SI) : (Cₛ (TopCat.of (SI × SI))).X 1 :=
  squareSimplexChain (squareHorizontalEdge t)

private abbrev verticalChain (s : SI) : (Cₛ (TopCat.of (SI × SI))).X 1 :=
  squareSimplexChain (squareVerticalEdge s)

private theorem d_map {A B : ChainComplex (ModuleCat ℤ) ℕ} (f : A ⟶ B)
    (i j : ℕ) (x : A.X i) : B.d i j (f.f i x) = f.f j (A.d i j x) := by
  rw [← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply]

private theorem halfEdge_corner (b : Bool) (t s : SI) :
    (halfEdgeChain b t).f 0
        (squareSimplexChain (ContinuousMap.const _ (squareEdgeCorner t s))) =
      squareSimplexChain (ContinuousMap.const _ (squareEdgeCorner t (halfInterval b s))) := by
  rw [halfEdgeChain, chainComplexMap_squareSimplexChain]
  rfl

private theorem halfChain_vertical (b : Bool) (s : SI) :
    (halfChain b).f 1 (verticalChain s) = verticalChain (halfInterval b s) := by
  rw [halfChain, chainComplexMap_squareSimplexChain]
  rfl

private def subdivisionAmbientChain : (Cₛ (TopCat.of (SI × SI))).X 2 :=
  areaChain - (halfChain false).f 2 areaChain - (halfChain true).f 2 areaChain

private def subdivisionEdgeChain (t : SI) : (Cₛ (TopCat.of (squareEdgeSet t))).X 1 :=
  edgeChain t - (halfEdgeChain false t).f 1 (edgeChain t) -
    (halfEdgeChain true t).f 1 (edgeChain t)

private def subdivisionHorizontalChain (t : SI) : (Cₛ (TopCat.of (SI × SI))).X 1 :=
  horizontalChain t - (halfChain false).f 1 (horizontalChain t) -
    (halfChain true).f 1 (horizontalChain t)

private theorem d_subdivisionEdgeChain (t : SI) :
    (Cₛ (TopCat.of (squareEdgeSet t))).d 1 0 (subdivisionEdgeChain t) = 0 := by
  simp only [subdivisionEdgeChain, edgeChain, map_sub, d_map, d_squareEdgePath]
  rw [halfEdge_corner false t 1, halfEdge_corner false t 0,
    halfEdge_corner true t 1, halfEdge_corner true t 0]
  simp only [halfInterval_false_zero, halfInterval_false_one,
    halfInterval_true_zero, halfInterval_true_one]
  abel

private theorem inclusion_subdivisionEdgeChain (t : SI) :
    (𝔐 (edgeInclusion t)).f 1 (subdivisionEdgeChain t) =
      subdivisionHorizontalChain t := by
  simp only [subdivisionEdgeChain, subdivisionHorizontalChain, edgeChain, horizontalChain,
    halfEdgeChain, halfChain, map_sub, chainComplexMap_squareSimplexChain]
  rfl

private theorem d_subdivisionAmbientChain :
    (Cₛ (TopCat.of (SI × SI))).d 2 1 subdivisionAmbientChain =
      subdivisionHorizontalChain 0 - subdivisionHorizontalChain 1 := by
  have hbase : (Cₛ (TopCat.of (SI × SI))).d 2 1 areaChain =
      horizontalChain 0 - horizontalChain 1 + (verticalChain 1 - verticalChain 0) :=
    d_squareTriangles
  unfold subdivisionAmbientChain
  rw [map_sub, map_sub, d_map, d_map, hbase]
  simp only [map_add, map_sub, subdivisionHorizontalChain]
  rw [halfChain_vertical false 1, halfChain_vertical false 0,
    halfChain_vertical true 1, halfChain_vertical true 0]
  simp only [halfInterval_false_zero, halfInterval_false_one,
    halfInterval_true_zero, halfInterval_true_one]
  abel

private theorem inclusion_side_zero (l : (Cₛ (TopCat.of (squareEdgeSet 0))).X 1) :
    (labelledInclusion (TopCat.of (SI × SI)) stripSquareLabels).f 1
        (PolygonClass.side (X := TopCat.of (SI × SI)) stripSquareLabels 0 1 l) =
      (𝔐 (edgeInclusion 0)).f 1 l := by
  have h := ConcreteCategory.congr_hom
    (PolygonClass.side_labelledInclusion (X := TopCat.of (SI × SI)) stripSquareLabels
      (0 : Fin 2) 1) l
  exact h

private theorem inclusion_side_one (l : (Cₛ (TopCat.of (squareEdgeSet 1))).X 1) :
    (labelledInclusion (TopCat.of (SI × SI)) stripSquareLabels).f 1
        (PolygonClass.side (X := TopCat.of (SI × SI)) stripSquareLabels 1 1 l) =
      (𝔐 (edgeInclusion 1)).f 1 l := by
  have h := ConcreteCategory.congr_hom
    (PolygonClass.side_labelledInclusion (X := TopCat.of (SI × SI)) stripSquareLabels
      (1 : Fin 2) 1) l
  exact h

private def squareEdgeHomeomorph (t : SI) : squareEdgeSet t ≃ₜ SI where
  toFun x := x.val.1
  invFun s := ⟨(s, t), rfl⟩
  left_inv x := by apply Subtype.ext; exact Prod.ext rfl x.property.symm
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

private instance (t : SI) : ContractibleSpace (squareEdgeSet t) :=
  (squareEdgeHomeomorph t).contractibleSpace

/-- The actual integral mapping-cone difference of the square and its two half-squares. -/
def squareSubdivisionClass : PolygonClass (TopCat.of (SI × SI)) stripSquareLabels :=
  PolygonClass.ofChains (X := TopCat.of (SI × SI)) stripSquareLabels subdivisionAmbientChain
    (PolygonClass.side (X := TopCat.of (SI × SI)) stripSquareLabels 0 1 (subdivisionEdgeChain 0) +
      PolygonClass.side (X := TopCat.of (SI × SI)) stripSquareLabels 1 1 (-subdivisionEdgeChain 1))

/-- Square subdivision preserves the full integral labelled class, with no premise. -/
theorem squareSubdivisionClass_eq_zero : squareSubdivisionClass = 0 := by
  let : ∀ j, ContractibleSpace (stripSquareLabels j) := fun j ↦ by
    refine Fin.cases ?_ ?_ j
    · change ContractibleSpace (squareEdgeSet 0)
      infer_instance
    · intro i
      change ContractibleSpace (squareEdgeSet 1)
      infer_instance
  unfold squareSubdivisionClass
  apply ofChains_eq_zero_of_contractible_sides
  · exact d_subdivisionEdgeChain 0
  · change (Cₛ (TopCat.of (squareEdgeSet 1))).d 1 0 (-subdivisionEdgeChain 1) = 0
    rw [map_neg, d_subdivisionEdgeChain, neg_zero]
  · rw [map_add, map_neg, map_neg, inclusion_side_zero, inclusion_side_one,
      inclusion_subdivisionEdgeChain, inclusion_subdivisionEdgeChain,
      d_subdivisionAmbientChain]
    abel

end JainFirst.Native.BlockG2

module

public import JainFirst.J0TriangleMarkedIsolation
public import JainFirst.RoundAreaNormalization
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.J0TriangleMarkedIsolation
import all JainFirst.Floer.Triangle
import all JainFirst.Floer.Disc
import all JainFirst.TrineHolomorphicDisc

/-!
# Exact triangle disc counts at the fixed product structure

J0R5 proves uniqueness up to reparametrization through one boundary point.
The explicit smooth disc supplies nonemptiness there. Physical rotations and
cyclic permutation then give exactly one disc in each of the three diagonal
classes through every triangle point. These are actual marked-disc quotients.
-/

public noncomputable section

open CategoryTheory Filter Function Metric Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private def explicitDisc : Disc triangleModel triangle where
  toFun := roundTrineDisc
  smooth := contMDiff_roundTrineDisc.contMDiffOn
  boundary z hz := trineDisc_boundary z (mem_sphere_zero_iff_norm.1 hz)

private theorem explicitDisc_holomorphic : explicitDisc.IsHolomorphic
    triangleProductStructure := by
  have hcoord : triangleCoordinates ∘ explicitDisc = trineDisc := by
    funext z
    rw [comp_apply, show explicitDisc z = roundTrineDisc z from rfl,
      triangleCoordinates_apply]
    exact riemannTrineToRound.symm_apply_apply (trineDisc z)
  apply triangle_holomorphic_of_coordinates explicitDisc
  rw [hcoord]
  simpa only [modelWithCornersSelf_prod] using mdifferentiable_trineDisc.mdifferentiableOn

private theorem explicitDisc_class : explicitDisc.relClass = trineDiagonalBasis 0 := by
  have hp : explicitDisc.pairMap = TrineHolomorphicDisc.explicit.pairMap :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  have h : explicitDisc.relClass = TrineHolomorphicDisc.explicit.relClass := by
    rw [Disc.relClass, hp, complexOrientedDiskClass_eq_neg_standard, map_neg]
    rfl
  exact h.trans TrineHolomorphicDisc.relClass_explicit

private theorem nonempty_explicitFiber :
    Nonempty (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis 0) j0R5_explicitBoundaryPoint) := by
  let u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis 0) :=
    { map := ⟨explicitDisc, explicitDisc_holomorphic⟩
      class_eq := explicitDisc_class
      mark := ⟨fun _ ↦ ⟨1, by simp⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩ }
  exact ⟨⟨Quotient.mk _ u, rfl⟩⟩

private theorem subsingleton_explicitFiber :
    Subsingleton (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis 0) j0R5_explicitBoundaryPoint) := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  obtain ⟨u, rfl⟩ := Quotient.exists_rep x
  obtain ⟨v, rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (j0R5_marked_reparametrized_of_evaluation_eq u v hx hy)

/-- Every diagonal-class marked evaluation fibre is nonempty, without a moduli premise. -/
theorem nonempty_triangleClassFiber (i : Fin 3) (p : triangle) :
    Nonempty (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis i) p) :=
  nonempty_explicitFiber.map
    (triangleProductClassZeroEvaluationFiberEquiv i j0R5_explicitBoundaryPoint p)

/-- Every diagonal-class marked evaluation fibre consists of a single orbit. -/
theorem subsingleton_triangleClassFiber (i : Fin 3) (p : triangle) :
    Subsingleton (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis i) p) := by
  let := subsingleton_explicitFiber
  exact (triangleProductClassZeroEvaluationFiberEquiv i
    j0R5_explicitBoundaryPoint p).symm.injective.subsingleton

/-- Each actual diagonal-class evaluation count at `J₀` is the integer one. -/
theorem card_triangleClassFiber (i : Fin 3) (p : triangle) :
    Nat.card (DiscEvaluationFiber (L := triangle) triangleProductStructure
      (trineDiagonalBasis i) p) = 1 := by
  let := subsingleton_triangleClassFiber i p
  let := nonempty_triangleClassFiber i p
  exact Nat.card_unique

/-- The full actual Maslov-two evaluation fibre through any triangle point has three elements. -/
theorem card_triangleMaslovTwoFiber (p : triangle) :
    Nat.card (MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) p) = 3 := by
  rw [Nat.card_congr
    (triangleProductMaslovTwoEvaluationFiberEquiv j0R5_explicitBoundaryPoint p), Nat.card_prod]
  rw [card_triangleClassFiber]
  simp

/-- The three classwise mod-two counts are all one. -/
theorem triangleClass_count (i : Fin 3) (p : triangle) :
    discEvaluationCount (L := triangle) triangleProductStructure (trineDiagonalBasis i) p =
      1 := by
  simp [discEvaluationCount, card_triangleClassFiber]

end JainFirst.Native.Slice.Block

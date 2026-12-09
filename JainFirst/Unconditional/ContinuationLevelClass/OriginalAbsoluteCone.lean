module

public import JainFirst.RelativeEvaluationCore
import all JainFirst.RelativeEvaluationCore
import all Mathlib.Algebra.Homology.ComplexShape

/-! The original labelled relative projection takes a closed oriented
component to its actual ambient class. This proof only uses the
defining labelled singular cone (no graph
count, moving family, winding, or analytic continuation dependency). -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace JainFirst.Unconditional.ContinuationLevelClass


set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000


-- The original cone definitions already give this characteristic
-- naturality square; using the thin homological core avoids importing
-- graph-count perturbation construction just to rewrite this map.
theorem original_labelled_absolute_of_relative_projection {ι : Type} {X : TopCat.{0}}
    (L : ι → Set X) (j : ι) :
    (TopPair.ofSubset (L j)).singularHomologyπ (ModuleCat.of ℤ ℤ) 2 ≫ PolygonClass.disc L j =
      PolygonClass.absolute L := by
  have hq : inr (JainFirst.pairInclusion X L j) ≫ PolygonClass.discComparison L j =
      PolygonClass.pairQuotient L j := by
    unfold PolygonClass.discComparison
    exact inr_desc _ _ _
  have hg : inr (JainFirst.pairInclusion X L j) ≫ PolygonClass.discInclusion L j =
      inr (labelledInclusion X L) := by
    ext n : 1
    change inrX (JainFirst.pairInclusion X L j) n ≫
      (PolygonClass.discInclusion L j).f n = inrX (labelledInclusion X L) n
    unfold PolygonClass.discInclusion
    rw [inrX_mapArrowHom_f]
    rfl
  change homologyMap (PolygonClass.pairQuotient L j) 2 ≫ _ = _
  rw [← hq, homologyMap_comp]
  unfold PolygonClass.disc PolygonClass.absolute
  rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc,
    ← homologyMap_comp, hg]

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.original_labelled_absolute_of_relative_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.original_labelled_absolute_of_relative_projection

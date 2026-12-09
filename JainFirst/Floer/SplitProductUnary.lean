module

public import JainFirst.Floer.SplitProductDifferential
import all JainFirst.Floer.SplitProductDifferential
import all JainFirst.CurvedAInfinity

/-!
# The existing unary operation is the geometric matrix differential

The finite matrix extension used in the split product theorem is exactly the unary
operation of the existing weighted geometric count family. Finiteness in all arities
is required here by the existing `FloerGeometry.counts` API. No count-boundary identity
or regularity premise is added by this comparison.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.SplitProduct

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {L : O → Set M} (D : FloerGeometry (form := form) L) (X Y : O)
  [∀ U V, Fintype (D.Generators U V)]
  [hfinite : ∀ n (Z : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (Z i.castSucc) (Z i.succ))
    (z : D.Generators (Z 0) (Z (Fin.last n))), Finite (D.Rigid Z x z)]

local instance : ∀ x y : D.Generators X Y, Finite (UnaryRigid D X Y x y) :=
  fun x y ↦ hfinite 1 ![X, Y] (unaryInput D X Y x) y

/-- The existing specialized geometric unary operation equals the linear extension of
its actual weighted rigid coefficients. -/
theorem unaryDifferential_eq_countDifferential {k : Type} [Field k] [CharP k 2]
    (w : ↥(PolygonClass (TopCat.of M) L) →+ Additive kˣ) :
    ((D.counts.map (FloerCountData.weightSpecialization w)).operations D.degree).differential
        X Y = countDifferential (unaryCoefficient D X Y w) := by
  let c := D.counts.map (FloerCountData.weightSpecialization w)
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  change (c.operations D.degree).differential X Y (Finsupp.single x 1) =
    countDifferential (unaryCoefficient D X Y w) (Finsupp.single x 1)
  have hd : (c.operations D.degree).differential X Y (Finsupp.single x 1) =
      c.operations D.degree 1 ![X, Y]
        (fun i : Fin 1 ↦ Finsupp.single (unaryInput D X Y x i) 1) := by
    change (c.operations D.degree 1 ![X, Y]).curryRight (fun i ↦ i.elim0)
      (Finsupp.single x 1) = _
    rw [MultilinearMap.curryRight_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  rw [hd, FloerCountData.operations_on_generators]
  apply Finsupp.ext
  intro y
  rw [FloerCountData.generatorValue_apply]
  exact (unaryCoefficient_eq_specialization D X Y w x y).symm.trans
    (countDifferential_single (unaryCoefficient D X Y w) x y).symm

end JainFirst.Floer.SplitProduct

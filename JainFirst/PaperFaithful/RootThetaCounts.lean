module

public import JainFirst.PaperFaithful.RootThetaZero
import all JainFirst.PaperFaithful.RootThetaZero
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity

/-!
# Native Taylor counts for Smith's linear comparison

Definition 3.1 of Smith 2308.03438v4, PDF p.22, specifies the linear Taylor map
Theta-one by polygons with one thick self-input, one distinguished mixed input, and
any number of ordinary inputs. In the repository's path order the thick input comes
first. This file defines every such native Taylor count by currying the SAME weighted
polygon operations. Evaluation on generators is proved to be their actual class count.

These are native multilinear maps, not independently supplied arrows called Theta.
Their identification with a full mixed Hochschild complex, coherent thick-boundary
perturbations and comparison with Smith's source data remain AD09. No chain complex,
source quasi-isomorphism, or source comparison square is manufactured from this family.
-/

public noncomputable section

open CategoryTheory TauCeti LinearMap
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {O : Type}

/-- AD09: the actual path starts with the universal self-edge and then the mixed edge.
The remaining edges are the specified ordinary source path, including its empty case. -/
@[expose] def smithThetaPath (T : O) {k : ℕ} (X : Fin (k + 1) → O) :
    Fin (k + 3) → O := Fin.cons T (Fin.cons T X)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) [∀ X Y, Fintype (D.Generators X Y)]
  (fR : PositiveRigidFiniteness D) {R : Type} [CommRing R] [CharP R 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (T : O)

local notation "Q" => FloerCountData.cochainQuiver (R := R) D.degree
local notation "m" => FloerCountData.operations (ringMonotoneCounts D fR w) D.degree

/-- AD09: the native linear Theta Taylor coefficient in every ordinary arity.
Its first argument is the actual universal self-cochain; its remaining arguments are
the actual mixed chord and ordinary path cochains. The same character weights them all. -/
@[expose] def countedSmithThetaComponent {k : ℕ} (X : Fin (k + 1) → O) :
    (D.Generators T T →₀ R) →ₗ[R]
      MultilinearMap (RingHom.id R)
        (fun i : Fin (k + 1) ↦
          (Q).hom ((smithThetaPath T X) i.succ.castSucc)
            ((smithThetaPath T X) i.succ.succ))
        ((Q).hom ((smithThetaPath T X) 0) ((smithThetaPath T X) (Fin.last (k + 2)))) :=
  ((m) (k + 2) (smithThetaPath T X)).curryLeft

/-- AD09: evaluating the curried map retains every input to the original native count.
This equality is definitional and does not invoke a source-model identification. -/
theorem countedSmithThetaComponent_apply {k : ℕ} (X : Fin (k + 1) → O)
    (c : D.Generators T T →₀ R)
    (x : ∀ i : Fin (k + 1),
      (Q).hom ((smithThetaPath T X) i.succ.castSucc)
        ((smithThetaPath T X) i.succ.succ)) :
    countedSmithThetaComponent D fR w T X c x =
      (m) (k + 2) (smithThetaPath T X) (Fin.cons c x) := rfl

/-- AD09: each matrix entry is exactly the full-class native positive polygon count
specialized by the fixed character. No loss of integral classes precedes weighting. -/
theorem countedSmithThetaComponent_generators {k : ℕ} (X : Fin (k + 1) → O)
    (c : D.Generators T T)
    (x : ∀ i : Fin (k + 1),
      D.Generators ((smithThetaPath T X) i.succ.castSucc)
        ((smithThetaPath T X) i.succ.succ))
    (z : D.Generators ((smithThetaPath T X) 0)
      ((smithThetaPath T X) (Fin.last (k + 2)))) :
    countedSmithThetaComponent D fR w T X (Finsupp.single c 1)
        (fun i ↦ Finsupp.single (x i) 1) z =
      ringWeightSpecialization w ((positiveClassCounts D fR).coeff (k + 2)
        (smithThetaPath T X) (Fin.cons c x) z) := by
  rw [countedSmithThetaComponent_apply]
  let y : ∀ i : Fin (k + 2), D.Generators ((smithThetaPath T X) i.castSucc)
      ((smithThetaPath T X) i.succ) := Fin.cons c x
  have he : Fin.cons (Finsupp.single c (1 : R)) (fun i ↦ Finsupp.single (x i) 1) =
      fun i ↦ Finsupp.single (y i) 1 := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [he, FloerCountData.operations_on_generators, FloerCountData.generatorValue_apply]
  rfl

/-- AD09: the empty ordinary word gives exactly the native binary right action.
Thus the previously proved chain equation is for the actual length-zero coefficient. -/
theorem countedSmithThetaComponent_zero (X : O) (c : D.Generators T T →₀ R)
    (x : D.Generators T X →₀ R) :
    ((countedSmithThetaComponent D fR w T ![X] c).curryRight (fun i ↦ i.elim0)) x =
      countedSmithRightAction D fR w T X c x := by
  simp only [countedSmithThetaComponent, countedSmithRightAction, smithThetaPath,
    ParityLinearQuiver.Operations.comp]
  rfl

end JainFirst.PaperFaithful

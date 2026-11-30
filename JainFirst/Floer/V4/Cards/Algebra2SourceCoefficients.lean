module

public import JainFirst.Floer.V4.Cards.Algebra2CountEvaluation
import all JainFirst.Floer.V4.Cards.Algebra2CountEvaluation
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity
import all Mathlib.Data.Fin.Tuple.Basic
import all Mathlib.LinearAlgebra.Multilinear.Basic
import all Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Source coefficients in the honest mixed equation

The source category and the mixed operations use different coefficient rings. The
compatibility condition below fixes every positive source coefficient after the given
algebra map. Multilinearity promotes this basis condition to all source cochains.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.AInfinityCategory
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V4.AlgebraFunctor

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

variable {E H M O P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)] (fR : V3.PositiveRigidFiniteness D)
  {k R : Type} [Field k] [CharP k 2] [CommRing R] [CharP R 2] [Algebra k R]
  (w : PolygonClass (TopCat.of M) L →+ Additive Rˣ) (j : P → O)
  (C : AInfinityCategory (V3.sourceQuiver D k j))

omit [CharP k 2] [CharP R 2] in
private theorem scalarLift_apply {G : Type*} (a : G →₀ k) (z : G) :
    scalarLift (k := k) (R := R) a z = algebraMap k R (a z) := rfl

/-- Read a source operation in the specified free chord modules. This only unfolds the
source quiver and does not change the operation or its coefficients. -/
def sourceOperation (n : ℕ) (X : Fin (n + 1) → P) :
    MultilinearMap (RingHom.id k)
      (fun i : Fin n ↦ D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ k)
      (D.Generators (j (X 0)) (j (X (Fin.last n))) →₀ k) :=
  C.m n X

/-- Every source operation has the same coefficients as the restricted ring-valued counts.
This condition concerns only source polygons and includes the given algebra map. -/
def SourceCoefficientCompatibility : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → P)
    (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)))
    (z : D.Generators (j (X 0)) (j (X (Fin.last n)))),
    algebraMap k R (sourceOperation D j C n X (fun i ↦ Finsupp.single (x i) 1) z) =
      (V3.ringMonotoneCounts D fR w).coeff n (j ∘ X) x z

/-- Source coefficient compatibility is equivalent to compatibility on arbitrary cochains. -/
theorem sourceCoefficientCompatibility_iff : SourceCoefficientCompatibility D fR w j C ↔
    ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → P)
      (x : ∀ i : Fin n, D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ k),
      scalarLift (sourceOperation D j C n X x) =
        (V3.ringMonotoneCounts D fR w).operations D.degree n
        (j ∘ X) (fun i ↦ scalarLift (x i)) := by
  constructor
  · intro h n hn X x
    let mr : MultilinearMap (RingHom.id R)
        (fun i : Fin n ↦ D.Generators (j (X i.castSucc)) (j (X i.succ)) →₀ R)
        (D.Generators (j (X 0)) (j (X (Fin.last n))) →₀ R) :=
      (V3.ringMonotoneCounts D fR w).operations D.degree n (j ∘ X)
    have he : (scalarLift (k := k) (R := R)).compMultilinearMap
        (sourceOperation D j C n X) =
        (mr.restrictScalars k).compLinearMap (fun _ ↦ scalarLift) := by
      apply Module.Basis.ext_multilinear (fun _ ↦ Finsupp.basisSingleOne)
      intro y
      ext z
      simp only [mr, LinearMap.compMultilinearMap_apply, Finsupp.coe_basisSingleOne,
        MultilinearMap.compLinearMap_apply, MultilinearMap.coe_restrictScalars,
        scalarLift_single, scalarLift_apply]
      have hm : mr (fun i ↦ Finsupp.single (y i) 1) =
          (V3.ringMonotoneCounts D fR w).generatorValue (j ∘ X) y :=
        (V3.ringMonotoneCounts D fR w).operations_on_generators D.degree (j ∘ X) y
      have hc := (congrArg (fun a : D.Generators (j (X 0))
        (j (X (Fin.last n))) →₀ R ↦ a z) hm).trans
          ((V3.ringMonotoneCounts D fR w).generatorValue_apply (j ∘ X) y z)
      exact (h n hn X y z).trans hc.symm
    exact DFunLike.congr_fun he x
  · intro h n hn X x z
    have he := congrArg (fun a ↦ a z) (h n hn X (fun i ↦ Finsupp.single (x i) 1))
    simp only [scalarLift_single, FloerCountData.operations_on_generators,
      scalarLift_apply] at he
    exact he.trans ((V3.ringMonotoneCounts D fR w).generatorValue_apply (j ∘ X) x z)

/-- Specializing class coefficients commutes with the source class map whenever the
characters agree there. No equality away from source classes is needed. -/
theorem source_weight_specialization
    (w₀ : PolygonClass (TopCat.of M) (L ∘ j) →+ Additive kˣ)
    (hw : ∀ B, Additive.toMul (w (V3.pullbackClassMap j B)) =
      Units.map (algebraMap k R).toMonoidHom (Additive.toMul (w₀ B)))
    (a : AddMonoidAlgebra (ZMod 2) (PolygonClass (TopCat.of M) (L ∘ j))) :
    V3.ringWeightSpecialization w
        (AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (V3.pullbackClassMap j) a) =
      algebraMap k R (FloerCountData.weightSpecialization w₀ a) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single a]
  simp only [map_finsuppSum]
  apply Finset.sum_congr rfl
  intro B _
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, V3.ringWeightSpecialization,
    AddMonoidAlgebra.liftNCRingHom_single, FloerCountData.weightSpecialization_single,
    map_mul]
  congr 1
  · exact congrArg (fun f : ZMod 2 →+* R ↦ f (a.coeff B))
      (Subsingleton.elim (ZMod.castHom (dvd_refl 2) R)
        ((algebraMap k R).comp (ZMod.castHom (dvd_refl 2) k)))
  · change (Additive.toMul (w (V3.pullbackClassMap j B)) : Rˣ).val = _
    exact congrArg (fun u : Rˣ ↦ u.val) (hw B)

end JainFirst.Floer.V4.AlgebraFunctor

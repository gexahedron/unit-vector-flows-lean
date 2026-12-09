module

public import JainFirst.IteratedDualSocle
public import JainFirst.CliffordClosedOpenCompletion
public import JainFirst.PaperFaithful.CO2.QuantumBasis
import all JainFirst.CliffordQuantumJacobian
import all JainFirst.EquatorCompletion
import all JainFirst.EquatorJacobian

/-! # The one-class injectivity test in the sphere quantum presentation

Use the squarefree incidence basis at zero weights to identify the square-zero
quotient with iterated dual numbers. Translating the point classes then gives
Lemma 3.3 on the actual quantum source of the completed closed–open map.
-/

public noncomputable section

open IteratedDualNumbers MvPolynomial JainFirst.EquatorJacobian
open JainFirst.CliffordClosedOpen JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.CO2

variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

/-- Evaluate a tower on an ordered family of square-zero elements. -/
private def evalTower {B : Type} [CommRing B] [Algebra k B] :
    (n : ℕ) → (x : Fin n → B) → (∀ i, x i * x i = 0) → (Tower k n →ₐ[k] B)
  | 0, _, _ => Algebra.ofId k B
  | n + 1, x, hx => DualNumber.lift ⟨(evalTower n (fun i => x i.succ)
      (fun i => hx i.succ), x 0), hx 0, fun _ => Commute.all _ _⟩

private theorem evalTower_generator {B : Type} [CommRing B] [Algebra k B]
    (n : ℕ) (x : Fin n → B) (hx : ∀ i, x i * x i = 0) (i : Fin n) :
    evalTower (k := k) n x hx (generator k n i) = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact DualNumber.lift_apply_eps _
    · simpa only [evalTower, generator, Fin.cases_succ, DualNumber.lift_apply_inl] using
        ih (fun j => x j.succ) (fun j => hx j.succ) j

private abbrev zeroWeights (ι k : Type) [Zero k] := fun _ : ι => (0 : k)

omit [Fintype ι] [DecidableEq ι] in
private theorem zeroSquare (i : ι) : pointClass (zeroWeights ι k) i *
    pointClass (zeroWeights ι k) i = 0 := by
  simpa [← sq, zeroWeights] using pointClass_sq (zeroWeights ι k) i

private def towerToZero : Tower k (Fintype.card ι) →ₐ[k] SphereQuantumPresentation (zeroWeights ι k) :=
  evalTower _ (fun j => pointClass _ ((Fintype.equivFin ι).symm j)) (fun _ => zeroSquare _)

omit [DecidableEq ι] in
private theorem towerToZero_generator (i : ι) :
    towerToZero (k := k) (ι := ι) (generator k _ (Fintype.equivFin ι i)) = pointClass (zeroWeights ι k) i := by
  simp [towerToZero, evalTower_generator]

private theorem towerToZero_socle :
    towerToZero (k := k) (ι := ι) (socle k (Fintype.card ι)) = quantumBasis (zeroWeights ι k) Finset.univ := by
  rw [← prod_generator_eq_socle, map_prod, quantumBasis_apply]
  exact ((Fintype.equivFin ι).prod_comp _).symm.trans
    (Finset.prod_congr rfl fun i _ => towerToZero_generator i)

private theorem towerToZero_bijective : Function.Bijective (towerToZero (ι := ι) (k := k)) := by
  constructor
  · apply (ringHom_injective_iff_socle_ne_zero k _ (towerToZero (k := k) (ι := ι)).toRingHom).2
    change towerToZero (k := k) (ι := ι) (socle k _) ≠ 0
    rw [towerToZero_socle]
    exact (quantumBasis (zeroWeights ι k)).ne_zero _
  · change Function.Surjective (towerToZero (k := k) (ι := ι)).toLinearMap
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← (quantumBasis (zeroWeights ι k)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    refine ⟨∏ i ∈ s, generator k _ (Fintype.equivFin ι i), ?_⟩
    simp only [AlgHom.toLinearMap_apply, map_prod, towerToZero_generator, quantumBasis_apply]

omit [Fintype ι] [DecidableEq ι] in
private theorem zeroIdeal : criticalIdeal (zeroWeights ι k) = squareZeroIdeal ι k := by
  simp [criticalIdeal, squareZeroIdeal, zeroWeights]

variable (q roots : ι → k) [CharP k 2] (hroot : ∀ i, roots i ^ 2 = q i)

/-- Translation followed by the inverse of evaluation on the squarefree variables. -/
def quantumTowerEquiv : SphereQuantumPresentation q ≃ₐ[k] Tower k (Fintype.card ι) :=
  ((criticalQuotientEquiv roots q hroot).trans (Ideal.quotientEquivAlgOfEq k zeroIdeal.symm)).trans
    (AlgEquiv.ofBijective towerToZero towerToZero_bijective).symm

/-- The product of the translated quantum point classes. This includes the empty product. -/
def quantumSocle : SphereQuantumPresentation q := ∏ i, (pointClass q i - algebraMap k _ (roots i))

omit [Fintype ι] [DecidableEq ι] in
private theorem translatePoint (i : ι) :
    criticalQuotientEquiv roots q hroot (pointClass q i - algebraMap k _ (roots i)) =
      Ideal.Quotient.mk _ (X i) := by
  rw [map_sub, AlgEquiv.commutes, pointClass, criticalQuotientEquiv_mk_X, map_add]
  exact add_sub_cancel_right _ _

/-- The explicit top monomial maps to the distinguished element of the dual-number tower. -/
theorem quantumTowerEquiv_socle :
    quantumTowerEquiv q roots hroot (quantumSocle q roots) = socle k (Fintype.card ι) := by
  apply (AlgEquiv.ofBijective towerToZero towerToZero_bijective).injective
  simp only [quantumTowerEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    AlgEquiv.ofBijective_apply, towerToZero_socle, quantumSocle, map_prod, quantumBasis_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [translatePoint, Ideal.quotientEquivAlgOfEq_mk]
  rfl

include hroot in
/-- A multiplicatively stable kernel in the named quantum presentation is detected on one class. -/
theorem quantum_injective_iff_socle {A : Type*} [AddCommGroup A]
    (f : SphereQuantumPresentation q →+ A)
    (hstable : ∀ a b, f a = 0 → f (a * b) = 0) :
    Function.Injective f ↔ f (quantumSocle q roots) ≠ 0 := by
  let e := quantumTowerEquiv q roots hroot
  have hs : e.symm (socle k _) = quantumSocle q roots :=
    e.injective (by rw [e.apply_symm_apply]; exact (quantumTowerEquiv_socle q roots hroot).symm)
  have h := additive_injective_iff_socle_ne_zero k _ (f.comp e.symm.toRingEquiv.toAddMonoidHom)
    (fun a b ha => by
      change f (e.symm (a * b)) = 0
      rw [map_mul]
      exact hstable _ _ ha)
  change Function.Injective (f ∘ e.symm) ↔ f (e.symm _) ≠ 0 at h
  rw [hs] at h
  refine ⟨fun hf => h.mp (hf.comp e.symm.injective), fun htop a b hab => ?_⟩
  apply e.injective
  apply h.mpr htop
  simpa only [Function.comp_apply, e.symm_apply_apply] using hab

/-- The product of the completed parameters is nonzero modulo their squares. -/
theorem completed_socle_ne_zero (u : ι → kˣ) (hu : ∀ i, (u i : k) ^ 2 = q i) :
    Ideal.Quotient.mk ((laurentCriticalIdeal q).map (algebraMap (Laurent ι k) (Completion u)))
      (∏ i, algebraMap (Laurent ι k) (Completion u) (criticalParameter u i)) ≠ 0 := by
  let e := completedQuantumJacobianEquiv u hu
  have hs : quantumSocle q (fun i => (u i : k)) ≠ 0 := by
    intro h
    apply socle_ne_zero k (Fintype.card ι)
    rw [← quantumTowerEquiv_socle q _ hu, h, map_zero]
  have he : e (quantumSocle q (fun i => (u i : k))) =
      ∏ i, Ideal.Quotient.mk ((laurentCriticalIdeal q).map (algebraMap (Laurent ι k) (Completion u)))
        (algebraMap (Laurent ι k) (Completion u) (criticalParameter u i)) := by
    rw [quantumSocle, map_prod]
    exact Finset.prod_congr rfl fun i _ =>
      show e (pointClass q i - algebraMap k _ (u i : k)) =
        Ideal.Quotient.mk _ (algebraMap (Laurent ι k) (Completion u) (criticalParameter u i)) by
        rw [map_sub e, e.commutes, completedQuantumJacobianEquiv_pointClass, criticalParameter,
          map_sub (algebraMap (Laurent ι k) (Completion u)), map_sub (Ideal.Quotient.mk _)]
        rfl
  rw [map_prod, ← he]
  exact (map_ne_zero_iff e e.injective).2 hs

end JainFirst.PaperFaithful.CO2

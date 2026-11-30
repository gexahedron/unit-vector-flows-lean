module

public import JainFirst.AInfinityCohomology
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The split tensor calculation for Floer cochains

The algebraic tensor of the unary operations in characteristic two has differential
`d_A ⊗ 1 + 1 ⊗ d_B`. The curvature for split data, with unit cochains `e_A` and `e_B`, is
`m₀(A) ⊗ e_B + e_A ⊗ m₀(B)`. If both curvatures vanish, the tensor differential is square zero.
The field Künneth isomorphism for two-periodic complexes is the direct sum over
`p + q = n` of the cross products in parity `n`. These are the tensor statements in arities
zero and one used in task 20.

To apply these results in task 20, the geometric split-data comparison must identify the
product generators and parities with the tensor generators and show that the weighted rigid
differential counts give the tensor differential, including the identity factor in each term.
The weighted nullary count must give the split curvature with the indicated unit cochains.
The weight of a split class is the product of the factor weights. The geometric comparison
also has to identify this split model with the chosen Floer or pearl model.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace JainFirst

universe u v w

section LinearTensor

variable {K : Type u} [CommRing K] {A : Type v} {B : Type w}
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

/-- The tensor of two unary operations, using the sign convention of characteristic two. -/
def splitDifferential (dA : A →ₗ[K] A) (dB : B →ₗ[K] B) : A ⊗[K] B →ₗ[K] A ⊗[K] B :=
  dA.rTensor B + dB.lTensor A

/-- The tensor differential on a simple tensor. -/
@[simp]
theorem splitDifferential_tmul (dA : A →ₗ[K] A) (dB : B →ₗ[K] B) (a : A) (b : B) :
    splitDifferential dA dB (a ⊗ₜ[K] b) = dA a ⊗ₜ[K] b + a ⊗ₜ[K] dB b := by
  simp [splitDifferential]

/-- In characteristic two the square of the split differential is the sum of the squares. -/
theorem splitDifferential_sq [CharP K 2] (dA : A →ₗ[K] A) (dB : B →ₗ[K] B) :
    splitDifferential dA dB ∘ₗ splitDifferential dA dB =
      splitDifferential (dA ∘ₗ dA) (dB ∘ₗ dB) := by
  apply TensorProduct.ext'
  intro a b
  have h : (dA a ⊗ₜ[K] dB b) + (dA a ⊗ₜ[K] dB b) = 0 := by
    rw [← two_smul K, CharTwo.two_eq_zero (R := K), zero_smul]
  simp only [LinearMap.comp_apply, splitDifferential_tmul, map_add]
  rw [add_assoc, ← add_assoc (dA a ⊗ₜ[K] dB b), h, zero_add]

/-- The tensor differential of two square-zero differentials is square zero. -/
theorem splitDifferential_sq_zero [CharP K 2] (dA : A →ₗ[K] A) (dB : B →ₗ[K] B)
    (hA : dA ∘ₗ dA = 0) (hB : dB ∘ₗ dB = 0) :
    splitDifferential dA dB ∘ₗ splitDifferential dA dB = 0 := by
  rw [splitDifferential_sq, hA, hB]
  simp [splitDifferential]

/-- The curvature element for split data, given the two units and the two curvatures. -/
def splitCurvature (eA : A) (eB : B) (cA : A) (cB : B) : A ⊗[K] B :=
  cA ⊗ₜ[K] eB + eA ⊗ₜ[K] cB

/-- Zero factor curvatures give zero split curvature. -/
@[simp]
theorem splitCurvature_zero (eA : A) (eB : B) :
    splitCurvature (K := K) eA eB 0 0 = 0 := by
  simp [splitCurvature]

/-- When curvatures are scalar multiples of the units, the two scalar potentials add. -/
theorem splitCurvature_smul (eA : A) (eB : B) (cA cB : K) :
    splitCurvature eA eB (cA • eA) (cB • eB) = (cA + cB) • (eA ⊗ₜ[K] eB) := by
  rw [splitCurvature, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]

/-- In the product-generator basis, the split differential has the two factor matrix entries,
each multiplied by the identity entry in the other factor. -/
theorem splitDifferential_coefficient {α : Type v} {β : Type w}
    (dA : (α →₀ K) →ₗ[K] (α →₀ K)) (dB : (β →₀ K) →ₗ[K] (β →₀ K))
    (a a' : α) (b b' : β) :
    finsuppTensorFinsupp' K α β
        (splitDifferential dA dB (Finsupp.single a 1 ⊗ₜ[K] Finsupp.single b 1)) (a', b') =
      dA (Finsupp.single a 1) a' * Finsupp.single b (1 : K) b' +
        Finsupp.single a (1 : K) a' * dB (Finsupp.single b 1) b' := by
  simp only [splitDifferential_tmul, map_add, Finsupp.add_apply, finsuppTensorFinsupp'_apply_apply]

/-- In the product-generator basis, the split curvature has the two factor curvature entries,
each multiplied by the unit entry in the other factor. -/
theorem splitCurvature_coefficient {α : Type v} {β : Type w}
    (eA cA : α →₀ K) (eB cB : β →₀ K) (a : α) (b : β) :
    finsuppTensorFinsupp' K α β (splitCurvature eA eB cA cB) (a, b) =
      cA a * eB b + eA a * cB b := by
  simp only [splitCurvature, map_add, Finsupp.add_apply, finsuppTensorFinsupp'_apply_apply]

/-- Closed factor curvatures and units give closed split curvature. -/
theorem splitDifferential_curvature (dA : A →ₗ[K] A) (dB : B →ₗ[K] B)
    (eA cA : A) (eB cB : B) (heA : dA eA = 0) (hcA : dA cA = 0)
    (heB : dB eB = 0) (hcB : dB cB = 0) :
    splitDifferential dA dB (splitCurvature eA eB cA cB) = 0 := by
  simp [splitCurvature, heA, hcA, heB, hcB]

/-- The split differential, tensor binary product, and additive curvature satisfy the arity-one
curved Stasheff identity, given the factor identities and two-sided binary units. -/
theorem splitDifferential_square_curved [CharP K 2]
    (dA : A →ₗ[K] A) (dB : B →ₗ[K] B)
    (mA : A →ₗ[K] A →ₗ[K] A) (mB : B →ₗ[K] B →ₗ[K] B)
    (eA cA : A) (eB cB : B)
    (hAl : ∀ a, mA eA a = a) (hAr : ∀ a, mA a eA = a)
    (hBl : ∀ b, mB eB b = b) (hBr : ∀ b, mB b eB = b)
    (hA : ∀ a, dA (dA a) + mA cA a + mA a cA = 0)
    (hB : ∀ b, dB (dB b) + mB cB b + mB b cB = 0)
    (x : A ⊗[K] B) :
    splitDifferential dA dB (splitDifferential dA dB x) +
      TensorProduct.map₂ mA mB (splitCurvature eA eB cA cB) x +
      TensorProduct.map₂ mA mB x (splitCurvature eA eB cA cB) = 0 := by
  let m := TensorProduct.map₂ mA mB
  let c := splitCurvature (K := K) eA eB cA cB
  suffices h : (splitDifferential dA dB ∘ₗ splitDifferential dA dB) + m c + m.flip c = 0 by
    exact LinearMap.congr_fun h x
  rw [splitDifferential_sq]
  apply TensorProduct.ext'
  intro a b
  dsimp only [m, c]
  simp only [LinearMap.add_apply, LinearMap.flip_apply, splitDifferential_tmul,
    LinearMap.comp_apply, LinearMap.zero_apply, splitCurvature, map_add,
    TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, hAl, hAr, hBl, hBr]
  calc
    _ = (dA (dA a) + mA cA a + mA a cA) ⊗ₜ[K] b +
        a ⊗ₜ[K] (dB (dB b) + mB cB b + mB b cB) := by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    _ = 0 := by simp [hA, hB]

end LinearTensor

/-- The tensor signs for two-periodic cochain complexes, using the parity of the left factor. -/
instance parityTensorSigns : (ComplexShape.up (ZMod 2)).TensorSigns where
  ε' :=
    { toFun p := if p.toAdd = 0 then 1 else -1
      map_one' := rfl
      map_mul' p q := by
        change (if p.toAdd + q.toAdd = 0 then (1 : ℤˣ) else -1) =
          (if p.toAdd = 0 then 1 else -1) * (if q.toAdd = 0 then 1 else -1)
        exact (show ∀ i j : ZMod 2, (if i + j = 0 then (1 : ℤˣ) else -1) =
          (if i = 0 then 1 else -1) * (if j = 0 then 1 else -1) from by decide) p.toAdd q.toAdd }
  rel_add p q r h := by
    change p + 1 = q at h
    change p + r + 1 = q + r
    rw [← h]
    ac_rfl
  add_rel p q r h := by
    change p + 1 = q at h
    change r + p + 1 = r + q
    rw [← h, add_assoc]
  ε'_succ p q h := by
    change p + 1 = q at h
    subst q
    change (if p + 1 = 0 then (1 : ℤˣ) else -1) = -(if p = 0 then 1 else -1)
    exact (show ∀ i : ZMod 2, (if i + 1 = 0 then (1 : ℤˣ) else -1) =
      -(if i = 0 then 1 else -1) from by decide) p

namespace AInfinityCategory

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)

/-- The two-periodic Hom complex, with the restriction of `m₁` in each degree. -/
@[expose]
def homComplex (X Y : O) : CochainComplex (ModuleCat.{v} K) (ZMod 2) :=
  CochainComplex.of (fun p ↦ ModuleCat.of K ((Q.grading X Y).piece p))
    (fun p ↦ ModuleCat.ofHom ((C.m.differential X Y).restrict
      (p := (Q.grading X Y).piece p) (q := (Q.grading X Y).piece (p + 1))
      fun _ hx ↦ C.differential_mem_grade X Y hx))
    (fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Subtype.ext (LinearMap.congr_fun (C.differential_sq X Y) x)))

/-- Evaluation of the differential on a homogeneous cochain is evaluation of `m₁`. -/
theorem homComplex_d_apply (X Y : O) (p : ZMod 2) (a : (Q.grading X Y).piece p) :
    (show (Q.grading X Y).piece (p + 1) from (C.homComplex X Y).d p (p + 1) a).val =
      C.m.differential X Y a := by
  simp [homComplex, CochainComplex.of.d]
  rfl

private theorem homComplex_d_apply_of_eq (X Y : O) {p q : ZMod 2} (h : p + 1 = q)
    (a : (Q.grading X Y).piece p) :
    (show (Q.grading X Y).piece q from (C.homComplex X Y).d p q a).val =
      C.m.differential X Y a := by
  subst q
  exact C.homComplex_d_apply X Y p a

private abbrev homComplexCycles (X Y : O) (p : ZMod 2) :=
  LinearMap.ker ((C.homComplex X Y).d p (p + 1)).hom

private def includeHomComplexCycles (X Y : O) (p : ZMod 2) :
    C.homComplexCycles X Y p →ₗ[K] C.Cycles X Y :=
  (((Q.grading X Y).piece p).subtype.comp (C.homComplexCycles X Y p).subtype).codRestrict _
    fun z ↦ by
      have hz := LinearMap.mem_ker.mp z.property
      have he := C.homComplex_d_apply X Y p z.val
      change (C.homComplex X Y).d p (p + 1) z.val = 0 at hz
      exact he.symm.trans (congrArg Subtype.val hz)

private def homComplexClass (X Y : O) (p : ZMod 2) :
    C.homComplexCycles X Y p →ₗ[K] (C.cohomologyGrading X Y).piece p :=
  ((C.cohomologyClass X Y).comp (C.includeHomComplexCycles X Y p)).codRestrict _
    fun z ↦ (C.mem_cohomologyGrading_iff).2
      ⟨C.includeHomComplexCycles X Y p z, z.val.property, rfl⟩

private theorem homComplexClass_surjective (X Y : O) (p : ZMod 2) :
    Function.Surjective (C.homComplexClass X Y p) := by
  intro h
  obtain ⟨f, hf, hf'⟩ := (C.mem_cohomologyGrading_iff).1 h.property
  let a : (Q.grading X Y).piece p := ⟨f.val, hf⟩
  have ha : a ∈ C.homComplexCycles X Y p := by
    apply Subtype.ext
    exact (C.homComplex_d_apply X Y p a).trans (LinearMap.mem_ker.mp f.property)
  exact ⟨⟨a, ha⟩, Subtype.ext hf'⟩

private theorem homComplexClass_eq_zero_iff (X Y : O) (p : ZMod 2)
    (z : C.homComplexCycles X Y p) :
    C.homComplexClass X Y p z = 0 ↔ z.val.val ∈ LinearMap.range (C.m.differential X Y) := by
  rw [Subtype.ext_iff]
  change (C.cohomologyClass X Y) (C.includeHomComplexCycles X Y p z) = 0 ↔ _
  rw [LinearMap.homologyπ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_boundariesInKer]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The categorical homology of the two-periodic Hom complex is the corresponding graded piece
of the total Floer cohomology. -/
def homComplexHomologyEquiv (X Y : O) (p : ZMod 2) :
    (C.homComplex X Y).homology p ≃ₗ[K] (C.cohomologyGrading X Y).piece p := by
  let P := C.homComplex X Y
  let G := Q.grading X Y
  have hprev : (p - 1) + 1 = p := sub_add_cancel _ _
  let hn : (ComplexShape.up (ZMod 2)).next p = p + 1 :=
    (ComplexShape.up _).next_eq' (ComplexShape.up_mk p (p + 1) rfl)
  let hp : (ComplexShape.up (ZMod 2)).prev p = p - 1 :=
    (ComplexShape.up _).prev_eq' (ComplexShape.up_mk (p - 1) p hprev)
  let e := P.moduleCatKerHomologyClass hn
  let f := C.homComplexClass X Y p
  have hker : LinearMap.ker e = LinearMap.ker f := by
    ext z
    simp only [LinearMap.mem_ker]
    change P.moduleCatKerHomologyClass hn z = 0 ↔ C.homComplexClass X Y p z = 0
    rw [P.moduleCatKerHomologyClass_eq_moduleCatHomologyClass,
      P.moduleCatHomologyClass_eq_zero_iff _ _ _ hp, C.homComplexClass_eq_zero_iff]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a.val, ?_⟩
      exact (C.homComplex_d_apply_of_eq X Y hprev a).symm.trans (congrArg Subtype.val ha)
    · rintro ⟨a, ha⟩
      let a' := DirectSum.decompose G.piece a (p - 1)
      have he := (C.differential_isHomogeneous X Y).map_decompose (p - 1) a
      rw [ha, hprev, DirectSum.decompose_of_mem_same _ z.val.property] at he
      refine ⟨a', Subtype.ext ?_⟩
      exact (C.homComplex_d_apply_of_eq X Y hprev a').trans he
  exact (e.quotKerEquivOfSurjective (P.moduleCatKerHomologyClass_surjective hn)).symm.trans
    ((Submodule.quotEquivOfEq e.ker f.ker hker).trans
      (f.quotKerEquivOfSurjective (C.homComplexClass_surjective X Y p)))

end AInfinityCategory

namespace FloerTensor

open HomologicalComplex

variable {K : Type u} [Field K]

/-- A cochain complex of vector spaces indexed by the two parities. -/
abbrev PeriodicComplex (K : Type u) [Field K] := CochainComplex (ModuleCat.{u} K) (ZMod 2)

/-- The field Künneth isomorphism in parity `n`, in the direction of the cross products. -/
def kunneth (A B : PeriodicComplex K) (n : ZMod 2) :
    GradedObject.Monoidal.tensorObj (fun p ↦ A.homology p) (fun q ↦ B.homology q) n ≅
      (HomologicalComplex.tensorObj A B).homology n :=
  asIso (homologyKunneth A B n)

/-- On each summand the Künneth isomorphism is the cohomology cross product. -/
theorem ι_kunneth (A B : PeriodicComplex K) (p q : ZMod 2) :
    GradedObject.Monoidal.ιTensorObj (fun i ↦ A.homology i) (fun i ↦ B.homology i)
        p q (p + q) rfl ≫ (kunneth A B (p + q)).hom =
      homologyCross A B p q (p + q) rfl :=
  ι_homologyKunneth A B (p + q) p q rfl

/-- On the `(p,q)` summand, the periodic tensor differential is `d_A ⊗ 1 + 1 ⊗ d_B` in
characteristic two. -/
theorem ι_tensor_d [CharP K 2] (A B : PeriodicComplex K) (p q : ZMod 2) :
    ιTensorObj A B p q (p + q) rfl ≫ (HomologicalComplex.tensorObj A B).d (p + q) (p + q + 1) =
      (A.d p (p + 1) ▷ B.X q) ≫
        ιTensorObj A B (p + 1) q (p + q + 1) (add_right_comm p 1 q) +
      (A.X p ◁ B.d q (q + 1)) ≫
        ιTensorObj A B p (q + 1) (p + q + 1) (add_assoc p q 1).symm := by
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.d₁_eq _ _ _ _ (ComplexShape.up_mk p (p + 1) rfl) q (p + q + 1) (by
      change p + 1 + q = p + q + 1
      exact add_right_comm p 1 q),
    mapBifunctor.ι_D₂,
    mapBifunctor.d₂_eq _ _ _ _ p (ComplexShape.up_mk q (q + 1) rfl) (p + q + 1) (by
      change p + (q + 1) = p + q + 1
      exact (add_assoc p q 1).symm)]
  simp only [ComplexShape.ε₁_def, one_smul, ComplexShape.ε₂_def]
  have hneg {M N : ModuleCat.{u} K} (f : M ⟶ N) : -f = f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [ModuleCat.hom_neg, LinearMap.neg_apply, neg_eq_iff_add_eq_zero,
      ← two_smul K, CharTwo.two_eq_zero (R := K), zero_smul]
  rcases Int.units_eq_one_or ((ComplexShape.up (ZMod 2)).ε p) with hp | hp
  · rw [hp, one_smul]
    rfl
  · rw [hp, Units.neg_smul, one_smul, hneg]
    rfl

/-- Componentwise linear identifications commuting with the split differential give a chain
isomorphism from the product model to the tensor complex. -/
def splitModelIso (A B P : PeriodicComplex K)
    (e : ∀ p, P.X p ≃ₗ[K] (HomologicalComplex.tensorObj A B).X p)
    (h : ∀ p (x : P.X p),
      e (p + 1) ((P.d p (p + 1)).hom x) =
        ((HomologicalComplex.tensorObj A B).d p (p + 1)).hom (e p x)) :
    P ≅ HomologicalComplex.tensorObj A B :=
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ (e p).toModuleIso) (by
    intro p q hp
    change p + 1 = q at hp
    subst q
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ (h p x).symm))

/-- Künneth for any model identified with the split tensor complex by a chain isomorphism. -/
def splitKunneth (A B P : PeriodicComplex K) (n : ZMod 2)
    (e : P ≅ HomologicalComplex.tensorObj A B) :
    GradedObject.Monoidal.tensorObj (fun p ↦ A.homology p) (fun q ↦ B.homology q) n ≅
      P.homology n :=
  kunneth A B n ≪≫ (homologyFunctor (ModuleCat.{u} K) (ComplexShape.up (ZMod 2)) n).mapIso e.symm

/-- Nonzero cohomology in parities `p` and `q` gives nonzero tensor cohomology in parity
`p + q`. -/
theorem nontrivial_homology_tensor (A B : PeriodicComplex K) (p q : ZMod 2)
    [Nontrivial (A.homology p)] [Nontrivial (B.homology q)] :
    Nontrivial ((HomologicalComplex.tensorObj A B).homology (p + q)) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A.homology p)
  obtain ⟨b, hb⟩ := exists_ne (0 : B.homology q)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K ha
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero K hb
  let ι := GradedObject.Monoidal.ιTensorObj (fun i ↦ A.homology i) (fun i ↦ B.homology i)
    p q (p + q) rfl
  let j := ι ≫ (kunneth A B (p + q)).hom
  have hjMono : Mono j := by
    dsimp [j, ι]
    infer_instance
  have hj : Function.Injective j.hom := (ModuleCat.mono_iff_injective j).mp hjMono
  refine nontrivial_of_ne (j.hom (a ⊗ₜ[K] b)) 0 fun hz ↦ ?_
  have ht : a ⊗ₜ[K] b = 0 := hj (hz.trans (map_zero j.hom).symm)
  have he := congrArg (fun t ↦ TensorProduct.lid K K (TensorProduct.map f g t)) ht
  exact mul_ne_zero hf hg (by simpa using he)

end FloerTensor
end JainFirst

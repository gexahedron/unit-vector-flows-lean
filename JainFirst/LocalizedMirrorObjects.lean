module

public import JainFirst.CurvedAInfinity
public import JainFirst.FloerCountData
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import all JainFirst.CurvedAInfinity
import all JainFirst.FloerCountData
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-!
# The objects and cochain operations of the localized mirror construction

For source object `T` of curvature `w e_T`, the mixed differential into a curvature-zero
object squares to `w` when `e_T` acts as a unit on mixed cochains. The two homogeneous
pieces give an actual finite free matrix factorization. The multilinear maps with a
fixed first mixed input are the components of the localized Yoneda formula.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti

namespace JainFirst.CurvedAInfinityCategory

universe u v

variable {R : Type v} [CommRing R] [CharP R 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, v} R O} (C : CurvedAInfinityCategory Q)

/-- The mixed differential has scalar square, by the arity-one curved Stasheff equation. -/
theorem mixed_differential_square (T P : O) (w : R) (e : Q.hom T T)
    (hT : C.m.curvature T = w • e) (hP : C.m.curvature P = 0)
    (hUnit : ∀ a, C.m.comp T T P e a = a) (a : Q.hom T P) :
    C.m.differential T P (C.m.differential T P a) = w • a := by
  have h := C.differential_square T P a
  rw [hT, hP, map_zero, add_zero, LinearMap.map_smul₂, hUnit, ← eq_neg_iff_add_eq_zero] at h
  have hz (x : Q.hom T P) : -x = x := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R, CharTwo.two_eq_zero (R := R), zero_smul]
  exact h.trans (hz _)

/-- The homogeneous cochains from the universal object to the image object. -/
abbrev mixedPiece (Q : ParityLinearQuiver.{u, v, v} R O) (T P : O) (p : ZMod 2) :=
  (Q.grading T P).piece p

private def mixedD₀ (T P : O) : mixedPiece Q T P 0 →ₗ[R] mixedPiece Q T P 1 :=
  (C.m.differential T P).restrict fun a ha ↦ by
    simpa only [zero_add] using C.differential_mem_grade T P ha

private def mixedD₁ (T P : O) : mixedPiece Q T P 1 →ₗ[R] mixedPiece Q T P 0 :=
  (C.m.differential T P).restrict fun a ha ↦ by
    have h : (1 + 1 : ZMod 2) = 0 := by decide
    simpa only [h] using C.differential_mem_grade T P ha

/-- The localized mirror image of one curvature-zero object, when the two mixed cochain
modules have finite free bases. -/
def mixedFactorization (T P : O) (w : R) (e : Q.hom T T)
    (hT : C.m.curvature T = w • e) (hP : C.m.curvature P = 0)
    (hUnit : ∀ a, C.m.comp T T P e a = a)
    [Module.Free R (mixedPiece Q T P 0)] [Module.Finite R (mixedPiece Q T P 0)]
    [Module.Free R (mixedPiece Q T P 1)] [Module.Finite R (mixedPiece Q T P 1)] :
    TauCeti.MatrixFactorization R w :=
  ⟨{ X₀ := FGModuleCat.of R (mixedPiece Q T P 0)
     X₁ := FGModuleCat.of R (mixedPiece Q T P 1)
     d₀ := FGModuleCat.ofHom (C.mixedD₀ T P)
     d₁ := FGModuleCat.ofHom (C.mixedD₁ T P)
     d₀_comp_d₁ := by
       apply FGModuleCat.hom_ext
       apply LinearMap.ext
       intro a
       apply Subtype.ext
       exact C.mixed_differential_square T P w e hT hP hUnit a
     d₁_comp_d₀ := by
       apply FGModuleCat.hom_ext
       apply LinearMap.ext
       intro a
       apply Subtype.ext
       exact C.mixed_differential_square T P w e hT hP hUnit a },
    inferInstance, inferInstance⟩

private def restrictMixedMap (T P P' : O) :
    (Q.ambient →ₗ[R] Q.ambient) →ₗ[R] (Q.hom T P →ₗ[R] Q.hom T P') where
  toFun f := Q.π T P' ∘ₗ f ∘ₗ Q.ι T P
  map_add' f g := by ext a; simp
  map_smul' r f := by ext a; simp

/-- The raw localized mirror component is obtained from the next-arity operation with
the mixed input in the first slot. -/
def localizedComponent (T : O) {n : ℕ} (X : Fin (n + 1) → O) :
    MultilinearMap (RingHom.id R) (fun i : Fin n ↦ Q.hom (X i.castSucc) (X i.succ))
      (Q.hom T (X 0) →ₗ[R] Q.hom T (X (Fin.last n))) :=
  (restrictMixedMap T (X 0) (X (Fin.last n))).compMultilinearMap <|
    (((C.m.extend (Fin.cons T X)).domDomCongr (finRotate (n + 1)).symm).curryRight).compLinearMap
      (fun i ↦ Q.ι (X i.castSucc) (X i.succ))

/-- The localized component on a cochain is the operation on the path with that cochain
prepended. -/
theorem localizedComponent_apply (T : O) {n : ℕ} (X : Fin (n + 1) → O)
    (x : (i : Fin n) → Q.hom (X i.castSucc) (X i.succ)) (a : Q.hom T (X 0)) :
    C.localizedComponent T X x a = C.m (n + 1) (Fin.cons T X) (Fin.cons a x) := by
  simp only [localizedComponent, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, restrictMixedMap, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, MultilinearMap.curryRight_apply, MultilinearMap.domDomCongr_apply,
    Fin.snoc_eq_cons_rotate, Equiv.apply_symm_apply]
  rw [ParityLinearQuiver.Operations.extend_apply]
  change Q.π T (X (Fin.last n)) (Q.ι T (X (Fin.last n)) _) = _
  rw [Q.π_ι]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact Q.π_ι T (X 0) a
  · exact Q.π_ι (X j.castSucc) (X j.succ) (x j)

open ParityLinearQuiver.Operations in
/-- The first localized component is a chain map into the mixed internal Hom.
The strict-unit relation at the curved object kills its ternary curvature insertion. -/
theorem localizedUnary_chain (T X Y : O) (w : R) (e : Q.hom T T)
    (hT : C.m.curvature T = w • e) (hX : C.m.curvature X = 0) (hY : C.m.curvature Y = 0)
    (hKill : ∀ (a : Q.hom T X) (f : Q.hom X Y), C.m.ternary e a f = 0)
    (a : Q.hom T X) (f : Q.hom X Y) :
    C.m.comp T X Y a (C.m.differential X Y f) =
      C.m.differential T Y (C.m.comp T X Y a f) +
        C.m.comp T X Y (C.m.differential T X a) f := by
  let path : Fin 3 → O := ![T, X, Y]
  let b : Fin 2 → Q.ambient := ![Q.ι T X a, Q.ι X Y f]
  have h0 : C.m.insertion path ⟨0, 0⟩ b = 0 := by
    have he : C.m.insertion path ⟨0, 0⟩ b =
        C.m.extend ![T, T, X, Y] ![C.m.extend ![T] ![], Q.ι T X a, Q.ι X Y f] := by
      refine C.m.insertion_eq (n := 2) (b := ⟨0, 0⟩) (I := ![T]) (J := ![T, T, X, Y])
        (y := ![]) (z := fun z ↦ ![z, Q.ι T X a, Q.ι X Y f]) ?_ ?_ ?_ ?_
      all_goals
        try intro z
        funext i
        fin_cases i <;> rfl
    rw [he, extend_zero, hT, map_smul]
    let M := C.m.extend ![T, T, X, Y]
    let x : Fin 3 → Q.ambient := ![Q.ι T T e, Q.ι T X a, Q.ι X Y f]
    have hupdate (c : Q.ambient) :
        Function.update x 0 c = ![c, Q.ι T X a, Q.ι X Y f] := by
      funext i
      fin_cases i <;> rfl
    rw [← hupdate, M.map_update_smul, RingHom.id_apply, hupdate]
    change w • C.m.extend ![T, T, X, Y] x = 0
    simp only [x, extend_three, hKill, map_zero, smul_zero]
  have h1 : C.m.insertion path ⟨0, 1⟩ b = 0 := by
    have he : C.m.insertion path ⟨0, 1⟩ b =
        C.m.extend ![T, X, X, Y] ![Q.ι T X a, C.m.extend ![X] ![], Q.ι X Y f] := by
      refine C.m.insertion_eq (n := 2) (b := ⟨0, 1⟩) (I := ![X]) (J := ![T, X, X, Y])
        (y := ![]) (z := fun z ↦ ![Q.ι T X a, z, Q.ι X Y f]) ?_ ?_ ?_ ?_
      all_goals
        try intro z
        funext i
        fin_cases i <;> rfl
    rw [he, extend_zero, hX, map_zero]
    exact (C.m.extend ![T, X, X, Y]).map_coord_zero (1 : Fin 3) rfl
  have h2 : C.m.insertion path ⟨0, 2⟩ b = 0 := by
    have he : C.m.insertion path ⟨0, 2⟩ b =
        C.m.extend ![T, X, Y, Y] ![Q.ι T X a, Q.ι X Y f, C.m.extend ![Y] ![]] := by
      refine C.m.insertion_eq (n := 2) (b := ⟨0, 2⟩) (I := ![Y]) (J := ![T, X, Y, Y])
        (y := ![]) (z := fun z ↦ ![Q.ι T X a, Q.ι X Y f, z]) ?_ ?_ ?_ ?_
      all_goals
        try intro z
        funext i
        fin_cases i <;> rfl
    rw [he, extend_zero, hY, map_zero]
    exact (C.m.extend ![T, X, Y, Y]).map_coord_zero (2 : Fin 3) rfl
  let x : (i : Fin 2) → Q.hom (path i.castSucc) (path i.succ) :=
    Fin.cons a (Fin.snoc (fun i ↦ i.elim0) f)
  have h := DFunLike.congr_fun (C.stasheff 2 path) x
  rw [stasheff_apply, zero_apply] at h
  have hb : (fun i : Fin 2 ↦ Q.ι (path i.castSucc) (path i.succ) (x i)) = b := by
    funext i
    fin_cases i <;> rfl
  rw [hb, Fintype.sum_sigma, Fin.sum_univ_succ] at h
  have hc : (∑ p : Fin 3, C.m.insertion path ⟨0, p⟩ b) = 0 := by
    rw [Fin.sum_univ_three, h0, h1, h2, zero_add, zero_add]
  change (∑ p : Fin 3, C.m.insertion path ⟨0, p⟩ b) + C.m.positiveStasheff path b = 0 at h
  rw [hc, zero_add] at h
  change C.m.positiveStasheff ![T, X, Y] ![Q.ι T X a, Q.ι X Y f] = 0 at h
  rw [positive_two] at h
  simp only [extend_two, extend_one, ← map_add] at h
  have hz := Q.inclusion_injective T Y (h.trans (map_zero _).symm)
  have hneg (c : Q.hom T Y) : -c = c := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R, CharTwo.two_eq_zero (R := R), zero_smul]
  have he : C.m.comp T X Y a (C.m.differential X Y f) +
      (C.m.differential T Y (C.m.comp T X Y a f) +
        C.m.comp T X Y (C.m.differential T X a) f) = 0 := by
    simpa only [add_assoc, add_comm, add_left_comm] using hz
  exact (eq_neg_iff_add_eq_zero.mpr he).trans (hneg _)

end JainFirst.CurvedAInfinityCategory

namespace JainFirst.FloerCountData

universe u v

variable {R : Type v} [CommRing R] {O : Type u} {G : O → O → Type v}

/-- A homogeneous free cochain is freely supported on the generators of that parity. -/
def freeGradingPieceEquiv {I : Type v} (degree : I → ZMod 2) (p : ZMod 2) :
    (freeGrading R degree).piece p ≃ₗ[R] {i : I // degree i = p} →₀ R :=
  Finsupp.supportedEquivFinsupp {i | degree i = p}

/-- Finitely many mixed generators give an actual matrix factorization for the localized
mirror object of the cochain quiver built from the counts. -/
def localizedFactorization [CharP R 2] (deg : ∀ X Y, G X Y → ZMod 2)
    (C : CurvedAInfinityCategory (cochainQuiver (R := R) deg)) (T P : O)
    [Finite (G T P)] (w : R) (e : G T T →₀ R)
    (hT : C.m.curvature T = w • e) (hP : C.m.curvature P = 0)
    (hUnit : ∀ a, C.m.comp T T P e a = a) : TauCeti.MatrixFactorization R w := by
  classical
  let e₀ := freeGradingPieceEquiv (R := R) (deg T P) 0
  let e₁ := freeGradingPieceEquiv (R := R) (deg T P) 1
  letI : Module.Free R (CurvedAInfinityCategory.mixedPiece (cochainQuiver (R := R) deg) T P 0) :=
    Module.Free.of_equiv e₀.symm
  letI : Module.Free R (CurvedAInfinityCategory.mixedPiece (cochainQuiver (R := R) deg) T P 1) :=
    Module.Free.of_equiv e₁.symm
  letI : Module.Finite R (CurvedAInfinityCategory.mixedPiece (cochainQuiver (R := R) deg) T P 0) :=
    Module.Finite.equiv e₀.symm
  letI : Module.Finite R (CurvedAInfinityCategory.mixedPiece (cochainQuiver (R := R) deg) T P 1) :=
    Module.Finite.equiv e₁.symm
  exact C.mixedFactorization T P w e hT hP hUnit

end JainFirst.FloerCountData

module

public import JainFirst.LocalizedMirrorFunctorCochain
public import JainFirst.LocalizedMirrorFunctorBlocks
public import JainFirst.ParityAInfinityFunctor
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.ParityDGCategory
import Mathlib.Tactic.FinCases

/-!
# The localized mirror functor

For the data of `LocalizedMirrorData`, the localized mirror functor (Smith, Definition 2.10, in
characteristic two, so without signs) sends an object `P` to the matrix factorization of its
mixed cochains `CF(T, P)`, and a path `x₁, …, xₙ` to the map
`a ↦ m_{n+1}(a, x₁, …, xₙ)`.
We check that these components have the parity of an A∞ functor, satisfy all its equations,
and take the chosen strict units to the DG identities.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti

namespace JainFirst.CurvedAInfinityCategory

universe u v

variable {R : Type v} [CommRing R] [CharP R 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, v} R O}

open ParityLinearQuiver.Operations

/-- The full A∞ subcategory on a family of objects of zero curvature. -/
@[expose]
def pullbackFlat (C : CurvedAInfinityCategory Q) {O' : Type u} (j : O' → O)
    (hj : ∀ P, C.m.curvature (j P) = 0) : AInfinityCategory (Q.pullback j) where
  toCurvedAInfinityCategory := C.pullback j
  curvature_zero X := by
    have h : (j ∘ (![X] : Fin 1 → O')) = ![j X] := by
      funext i
      fin_cases i
      rfl
    have he : ((C.m.pullback j).extend ![X]) ![] = C.m.extend (j ∘ (![X] : Fin 1 → O')) ![] :=
      rfl
    rw [h] at he
    simp only [ParityLinearQuiver.Operations.extend_zero] at he
    apply Q.inclusion_injective (j X) (j X)
    change (Q.ι (j X) (j X)) ((C.m.pullback j).curvature X) = Q.ι (j X) (j X) 0
    rw [← hj X]
    exact he

private theorem neg_eq_self' {M : Type*} [AddCommGroup M] [Module R M] (a : M) : -a = a := by
  rw [neg_eq_iff_add_eq_zero, ← two_smul R, CharTwo.two_eq_zero (R := R), zero_smul]

private theorem eq_of_add_eq_zero' {M : Type*} [AddCommGroup M] [Module R M] {a b : M}
    (h : a + b = 0) : a = b :=
  (eq_neg_of_add_eq_zero_left h).trans (neg_eq_self' (R := R) b)

namespace LocalizedMirrorData

variable {C : CurvedAInfinityCategory Q} {O' : Type u} {j : O' → O}
  (D : LocalizedMirrorData C j)

/-- The source of the localized mirror functor: the uncurved A∞ category on the objects
`j P`. -/
abbrev source : AInfinityCategory (Q.pullback j) :=
  C.pullbackFlat j D.curvature_obj

/-- The target of the localized mirror functor: the DG category of matrix factorizations. -/
abbrev target : AInfinityCategory (MatrixFactorization.dgQuiver D.potential) :=
  (MatrixFactorization.dgCategory D.potential).toAInfinity

/-- The components of the localized mirror functor: the operation with the mixed cochain
prepended as the first input. -/
def components : AInfinityCategory.FunctorComponents (Q := Q.pullback j)
    (Q' := MatrixFactorization.dgQuiver D.potential) D.obj :=
  fun n X ↦ (D.homOf (X 0) (X (Fin.last n))).compMultilinearMap
    (C.localizedComponent D.torus (j ∘ X))

/-- A component evaluates on a mixed cochain by prepending it. -/
theorem components_eval (n : ℕ) (X : Fin (n + 1) → O')
    (x : ∀ i : Fin n, Q.hom (j (X i.castSucc)) (j (X i.succ))) (a : D.Mixed (X 0)) :
    D.evalHom (X 0) (X (Fin.last n)) (D.components n X x) a =
      C.m (n + 1) (Fin.cons D.torus (j ∘ X)) (Fin.cons a x) := by
  rw [components, LinearMap.compMultilinearMap_apply, evalHom_homOf]
  exact C.localizedComponent_apply D.torus (j ∘ X) x a

/-- Evaluate an element of the target ambient module on a mixed cochain. -/
@[expose]
def evAmb (P P' : O') (a : D.Mixed P) :
    (MatrixFactorization.dgQuiver D.potential).ambient →ₗ[R] Q.ambient :=
  Q.ι D.torus (j P') ∘ₗ (D.evalHom P P').flip a ∘ₗ
    (MatrixFactorization.dgQuiver D.potential).π (D.obj P) (D.obj P')

theorem evAmb_apply (P P' : O') (a : D.Mixed P)
    (u : (MatrixFactorization.dgQuiver D.potential).ambient) :
    D.evAmb P P' a u = Q.ι D.torus (j P')
      (D.evalHom P P' ((MatrixFactorization.dgQuiver D.potential).π (D.obj P) (D.obj P') u) a) :=
  rfl

/-- The ambient component of the functor evaluates to the operation on the prepended path. -/
theorem evAmb_extend {k : ℕ} (Y : Fin (k + 1) → O') (z : Fin k → Q.ambient) {P P' : O'}
    (hP : Y 0 = P) (hP' : Y (Fin.last k) = P') (a : D.Mixed P) :
    D.evAmb P P' a (D.components.extend Y z) =
      C.m.extend (Fin.cons D.torus (j ∘ Y)) (Fin.cons (Q.ι D.torus (j P) a) z) := by
  subst hP hP'
  rw [evAmb_apply, AInfinityCategory.FunctorComponents.extend, LinearMap.compMultilinearMap_apply,
    ParityLinearQuiver.π_ι, MultilinearMap.compLinearMap_apply, components_eval,
    ParityLinearQuiver.Operations.extend_apply]
  congr 2
  funext i
  refine Fin.cases ?_ (fun t ↦ ?_) i
  · exact (Q.π_ι _ _ a).symm
  · rfl

/-- The ambient component of the functor lies in the Hom module of its endpoints. -/
theorem ι_π_componentsExtend {k : ℕ} (Y : Fin (k + 1) → O') (z : Fin k → Q.ambient)
    {P P' : O'} (hP : Y 0 = P) (hP' : Y (Fin.last k) = P') :
    (MatrixFactorization.dgQuiver D.potential).ι (D.obj P) (D.obj P')
        ((MatrixFactorization.dgQuiver D.potential).π (D.obj P) (D.obj P')
          (D.components.extend Y z)) = D.components.extend Y z := by
  rw [AInfinityCategory.FunctorComponents.extend, LinearMap.compMultilinearMap_apply]
  exact ParityLinearQuiver.ι_π_ι _ (congrArg D.obj hP) (congrArg D.obj hP') _

/-- Two elements of a target Hom module with the same evaluations are equal. -/
theorem eq_of_evAmb {P P' : O'} {u u' : (MatrixFactorization.dgQuiver D.potential).ambient}
    (hu : (MatrixFactorization.dgQuiver D.potential).ι (D.obj P) (D.obj P')
      ((MatrixFactorization.dgQuiver D.potential).π (D.obj P) (D.obj P') u) = u)
    (hu' : (MatrixFactorization.dgQuiver D.potential).ι (D.obj P) (D.obj P')
      ((MatrixFactorization.dgQuiver D.potential).π (D.obj P) (D.obj P') u') = u')
    (h : ∀ a, D.evAmb P P' a u = D.evAmb P P' a u') : u = u' := by
  rw [← hu, ← hu']
  congr 1
  exact D.homExt fun a ↦ Q.inclusion_injective _ _ (h a)

/-! ### The target operations -/

theorem target_extend_one (V : Fin 2 → TauCeti.MatrixFactorization R D.potential)
    (w : Fin 1 → (MatrixFactorization.dgQuiver D.potential).ambient) :
    D.target.m.extend V w = (MatrixFactorization.dgQuiver D.potential).ι (V 0) (V 1)
      ((MatrixFactorization.dgCategory D.potential).d (V 0) (V 1)
        ((MatrixFactorization.dgQuiver D.potential).π (V 0) (V 1) (w 0))) := by
  rw [ParityLinearQuiver.Operations.extend_apply]
  rfl

theorem target_extend_two (V : Fin 3 → TauCeti.MatrixFactorization R D.potential)
    (w : Fin 2 → (MatrixFactorization.dgQuiver D.potential).ambient) :
    D.target.m.extend V w = (MatrixFactorization.dgQuiver D.potential).ι (V 0) (V 2)
      ((MatrixFactorization.dgCategory D.potential).comp (V 0) (V 1) (V 2)
        ((MatrixFactorization.dgQuiver D.potential).π (V 0) (V 1) (w 0))
        ((MatrixFactorization.dgQuiver D.potential).π (V 1) (V 2) (w 1))) := by
  rw [ParityLinearQuiver.Operations.extend_apply]
  exact congrArg _ ((MatrixFactorization.dgCategory D.potential).apply_two V _)

theorem target_extend_ge_three {N : ℕ} (hN : 3 ≤ N)
    (V : Fin (N + 1) → TauCeti.MatrixFactorization R D.potential)
    (w : Fin N → (MatrixFactorization.dgQuiver D.potential).ambient) :
    D.target.m.extend V w = 0 :=
  (MatrixFactorization.dgCategory D.potential).extend_ge_three hN V w

/-- The target differential evaluates to the commutator with the mixed differentials. -/
theorem evAmb_target_one (V : Fin 2 → O') {P P' : O'} (h0 : V 0 = P) (h1 : V 1 = P')
    (w : Fin 1 → (MatrixFactorization.dgQuiver D.potential).ambient) (a : D.Mixed P) :
    D.evAmb P P' a (D.target.m.extend (D.obj ∘ V) w) =
      C.m.extend ![D.torus, j P'] ![D.evAmb P P' a (w 0)] +
        D.evAmb P P' (D.mixedDifferential P a) (w 0) := by
  subst h0 h1
  rw [target_extend_one, evAmb_apply]
  erw [ParityLinearQuiver.π_ι]
  change Q.ι _ _ (D.evalHom (V 0) (V 1)
    ((MatrixFactorization.dgCategory D.potential).d (D.obj (V 0)) (D.obj (V 1)) _) a) = _
  rw [evalHom_d, map_add, evAmb_apply, evAmb_apply, extend_one]
  rfl

/-- Target composition evaluates to composition of the two evaluations. -/
theorem evAmb_target_two (V : Fin 3 → O') {P P' : O'} (h0 : V 0 = P) (h2 : V 2 = P')
    (w : Fin 2 → (MatrixFactorization.dgQuiver D.potential).ambient) (a : D.Mixed P) :
    D.evAmb P P' a (D.target.m.extend (D.obj ∘ V) w) =
      D.evAmb (V 1) P' (Q.π D.torus (j (V 1)) (D.evAmb P (V 1) a (w 0))) (w 1) := by
  subst h0 h2
  rw [target_extend_two, evAmb_apply]
  erw [ParityLinearQuiver.π_ι]
  change Q.ι _ _ (D.evalHom (V 0) (V 2)
    ((MatrixFactorization.dgCategory D.potential).comp (D.obj (V 0)) (D.obj (V 1))
      (D.obj (V 2)) _ _) a) = _
  rw [evalHom_comp, evAmb_apply, evAmb_apply, ParityLinearQuiver.π_ι]
  rfl

/-! ### Low arities -/

/-- The unary source operation is the original differential. -/
theorem source_differential (X Y : O') :
    D.source.m.differential X Y = C.m.differential (j X) (j Y) := by
  ext f
  apply Q.inclusion_injective (j X) (j Y)
  have h := D.source.m.extend_one X Y f
  change C.m.extend (j ∘ ![X, Y]) ![Q.ι (j X) (j Y) f] = _ at h
  rw [show j ∘ ![X, Y] = ![j X, j Y] by funext i; fin_cases i <;> rfl, extend_one] at h
  exact h.symm

/-- The binary source operation is the original composition. -/
theorem source_comp (X Y Z : O') (f : Q.hom (j X) (j Y)) (g : Q.hom (j Y) (j Z)) :
    D.source.m.comp X Y Z f g = C.m.comp (j X) (j Y) (j Z) f g := by
  apply Q.inclusion_injective (j X) (j Z)
  have h := D.source.m.extend_two X Y Z f g
  change C.m.extend (j ∘ ![X, Y, Z]) ![Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g] = _ at h
  rw [show j ∘ ![X, Y, Z] = ![j X, j Y, j Z] by funext i; fin_cases i <;> rfl, extend_two] at h
  exact h.symm

/-- The unary component evaluates to binary composition after the mixed input. -/
theorem first_eval (X Y : O') (f : Q.hom (j X) (j Y)) (a : D.Mixed X) :
    D.evalHom X Y (D.components.first X Y f) a = C.m.comp D.torus (j X) (j Y) a f := by
  apply Q.inclusion_injective D.torus (j Y)
  have h := D.evAmb_extend ![X, Y] ![Q.ι (j X) (j Y) f] (P := X) (P' := Y) rfl rfl a
  have he : D.components.extend ![X, Y] ![Q.ι (j X) (j Y) f] =
      (MatrixFactorization.dgQuiver D.potential).ι (D.obj X) (D.obj Y)
        (D.components.first X Y f) := by
    rw [AInfinityCategory.FunctorComponents.first_apply]
    refine Eq.trans ?_ (AInfinityCategory.FunctorComponents.extend_included D.components ![X, Y]
      (Fin.snoc (fun i ↦ i.elim0) f))
    congr 1
    funext i
    fin_cases i
    rfl
  rw [he, evAmb_apply, ParityLinearQuiver.π_ι] at h
  rw [h, show (Fin.cons D.torus (j ∘ ![X, Y]) : Fin 3 → O) = ![D.torus, j X, j Y] by
    funext i; fin_cases i <;> rfl]
  exact extend_two _ _ _ _ _ _

/-- The binary component evaluates to the ternary operation after the mixed input. -/
theorem second_eval {X Y Z : O'} (f : Q.hom (j X) (j Y)) (g : Q.hom (j Y) (j Z))
    (a : D.Mixed X) :
    D.evalHom X Z (D.components.second (X := X) (Y := Y) (Z := Z) f g) a =
      C.m.ternary a f g := by
  apply Q.inclusion_injective D.torus (j Z)
  have h := D.evAmb_extend ![X, Y, Z] ![Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g]
    (P := X) (P' := Z) rfl rfl a
  have he : D.components.extend ![X, Y, Z] ![Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g] =
      (MatrixFactorization.dgQuiver D.potential).ι (D.obj X) (D.obj Z)
        (D.components.second (X := X) (Y := Y) (Z := Z) f g) := by
    rw [AInfinityCategory.FunctorComponents.second]
    refine Eq.trans ?_ (AInfinityCategory.FunctorComponents.extend_included D.components
      ![X, Y, Z] (Fin.cons f (Fin.snoc (fun i ↦ i.elim0) g)))
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [he, evAmb_apply, ParityLinearQuiver.π_ι] at h
  rw [h, show (Fin.cons D.torus (j ∘ ![X, Y, Z]) : Fin 4 → O) = ![D.torus, j X, j Y, j Z] by
    funext i; fin_cases i <;> rfl]
  exact extend_three _ _ _ _ _ _ _ _

/-- The strict unit kills the ternary operation with a mixed second input. -/
theorem unit_ternary (X Y : O') (a : D.Mixed X) (f : Q.hom (j X) (j Y)) :
    C.m.ternary D.unit a f = 0 := by
  apply Q.inclusion_injective D.torus (j Y)
  have h := D.unit_higher 0 ![X, Y] a (Fin.snoc (fun i ↦ i.elim0) f)
  rw [show (Fin.cons D.torus (Fin.cons D.torus (j ∘ ![X, Y])) : Fin 4 → O) =
      ![D.torus, D.torus, j X, j Y] by funext i; fin_cases i <;> rfl,
    show (Fin.cons (Q.ι D.torus D.torus D.unit) (Fin.cons (Q.ι D.torus (j (![X, Y] 0)) a)
      fun i ↦ Q.ι (j (![X, Y] i.castSucc)) (j (![X, Y] i.succ))
        ((Fin.snoc (fun i ↦ i.elim0) f : ∀ i : Fin 1, Q.hom (j (![X, Y] i.castSucc))
          (j (![X, Y] i.succ))) i)) : Fin 3 → Q.ambient) =
      ![Q.ι D.torus D.torus D.unit, Q.ι D.torus (j X) a, Q.ι (j X) (j Y) f] by
        funext i; fin_cases i <;> rfl, extend_three] at h
  rw [h, map_zero]

/-- The unary component is a chain map. -/
theorem components_chain (X Y : O') (f : Q.hom (j X) (j Y)) :
    D.components.first X Y (D.source.m.differential X Y f) =
      D.target.m.differential (D.obj X) (D.obj Y) (D.components.first X Y f) := by
  rw [source_differential, ParityDGCategory.toAInfinity_differential]
  apply D.homExt
  intro a
  rw [evalHom_d, first_eval, first_eval, first_eval]
  exact C.localizedUnary_chain D.torus (j X) (j Y) D.potential D.unit D.curvature_torus
    (D.curvature_obj X) (D.curvature_obj Y) (D.unit_ternary X Y) a f

/-- The arity-three curved Stasheff identity on a path with the mixed input in front. The
curvature of `T` contributes `w m₄(e_T, a, f, g) = 0`. -/
theorem binary_identity (X Y Z : O') (a : D.Mixed X) (f : Q.hom (j X) (j Y))
    (g : Q.hom (j Y) (j Z)) :
    C.m.comp D.torus (j X) (j Z) a (C.m.comp (j X) (j Y) (j Z) f g) +
        C.m.ternary a (C.m.differential (j X) (j Y) f) g +
        C.m.ternary a f (C.m.differential (j Y) (j Z) g) =
      C.m.differential D.torus (j Z) (C.m.ternary a f g) +
        C.m.ternary (C.m.differential D.torus (j X) a) f g +
        C.m.comp D.torus (j Y) (j Z) (C.m.comp D.torus (j X) (j Y) a f) g := by
  let T := D.torus
  let path : Fin 4 → O := ![T, j X, j Y, j Z]
  let b : Fin 3 → Q.ambient := ![Q.ι T (j X) a, Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g]
  have h0 : C.m.insertion path ⟨0, 0⟩ b = 0 := by
    have he : C.m.insertion path ⟨0, 0⟩ b = C.m.extend ![T, T, j X, j Y, j Z]
        ![C.m.extend ![T] ![], Q.ι T (j X) a, Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g] := by
      refine C.m.insertion_eq (n := 3) (b := ⟨0, 0⟩) (I := ![T]) (J := ![T, T, j X, j Y, j Z])
        (y := ![]) (z := fun z ↦ ![z, Q.ι T (j X) a, Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g])
        ?_ ?_ ?_ ?_
      all_goals
        try intro z
        funext i
        fin_cases i <;> rfl
    rw [he, extend_zero, D.curvature_torus, map_smul]
    have hu := D.unit_higher 1 ![X, Y, Z] a (Fin.cons f (Fin.snoc (fun i ↦ i.elim0) g))
    rw [show (Fin.cons T (Fin.cons T (j ∘ ![X, Y, Z])) : Fin 5 → O) = ![T, T, j X, j Y, j Z] by
      funext i; fin_cases i <;> rfl] at hu
    let x : Fin 4 → Q.ambient :=
      ![Q.ι T T D.unit, Q.ι T (j X) a, Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g]
    have hx : C.m.extend ![T, T, j X, j Y, j Z] x = 0 := by
      refine Eq.trans ?_ hu
      congr 1
      funext i
      fin_cases i <;> rfl
    have hupdate (c : Q.ambient) :
        Function.update x 0 c = ![c, Q.ι T (j X) a, Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g] := by
      funext i
      fin_cases i <;> rfl
    rw [← hupdate, (C.m.extend ![T, T, j X, j Y, j Z]).map_update_smul, RingHom.id_apply,
      hupdate]
    change D.potential • C.m.extend ![T, T, j X, j Y, j Z] x = 0
    rw [hx, smul_zero]
  have h1 : C.m.insertion path ⟨0, 1⟩ b = 0 := by
    have he : C.m.insertion path ⟨0, 1⟩ b = C.m.extend ![T, j X, j X, j Y, j Z]
        ![Q.ι T (j X) a, C.m.extend ![j X] ![], Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g] := by
      refine C.m.insertion_eq (n := 3) (b := ⟨0, 1⟩) (I := ![j X])
        (J := ![T, j X, j X, j Y, j Z]) (y := ![])
        (z := fun z ↦ ![Q.ι T (j X) a, z, Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g]) ?_ ?_ ?_ ?_
      all_goals
        try intro z
        funext i
        fin_cases i <;> rfl
    rw [he, extend_zero, D.curvature_obj X, map_zero]
    exact (C.m.extend ![T, j X, j X, j Y, j Z]).map_coord_zero (1 : Fin 4) rfl
  have h2 : C.m.insertion path ⟨0, 2⟩ b = 0 := by
    have he : C.m.insertion path ⟨0, 2⟩ b = C.m.extend ![T, j X, j Y, j Y, j Z]
        ![Q.ι T (j X) a, Q.ι (j X) (j Y) f, C.m.extend ![j Y] ![], Q.ι (j Y) (j Z) g] := by
      refine C.m.insertion_eq (n := 3) (b := ⟨0, 2⟩) (I := ![j Y])
        (J := ![T, j X, j Y, j Y, j Z]) (y := ![])
        (z := fun z ↦ ![Q.ι T (j X) a, Q.ι (j X) (j Y) f, z, Q.ι (j Y) (j Z) g]) ?_ ?_ ?_ ?_
      all_goals
        try intro z
        funext i
        fin_cases i <;> rfl
    rw [he, extend_zero, D.curvature_obj Y, map_zero]
    exact (C.m.extend ![T, j X, j Y, j Y, j Z]).map_coord_zero (2 : Fin 4) rfl
  have h3 : C.m.insertion path ⟨0, 3⟩ b = 0 := by
    have he : C.m.insertion path ⟨0, 3⟩ b = C.m.extend ![T, j X, j Y, j Z, j Z]
        ![Q.ι T (j X) a, Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g, C.m.extend ![j Z] ![]] := by
      refine C.m.insertion_eq (n := 3) (b := ⟨0, 3⟩) (I := ![j Z])
        (J := ![T, j X, j Y, j Z, j Z]) (y := ![])
        (z := fun z ↦ ![Q.ι T (j X) a, Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g, z]) ?_ ?_ ?_ ?_
      all_goals
        try intro z
        funext i
        fin_cases i <;> rfl
    rw [he, extend_zero, D.curvature_obj Z, map_zero]
    exact (C.m.extend ![T, j X, j Y, j Z, j Z]).map_coord_zero (3 : Fin 4) rfl
  let x' : (i : Fin 3) → Q.hom (path i.castSucc) (path i.succ) :=
    Fin.cons a (Fin.cons f (Fin.snoc (fun i ↦ i.elim0) g))
  have h := DFunLike.congr_fun (C.stasheff 3 path) x'
  rw [stasheff_apply, zero_apply] at h
  have hb : (fun i : Fin 3 ↦ Q.ι (path i.castSucc) (path i.succ) (x' i)) = b := by
    funext i
    fin_cases i <;> rfl
  rw [hb, Fintype.sum_sigma, Fin.sum_univ_succ] at h
  have hc : (∑ p : Fin 4, C.m.insertion path ⟨0, p⟩ b) = 0 := by
    rw [Fin.sum_univ_four, h0, h1, h2, h3, add_zero, add_zero, add_zero]
  change (∑ p : Fin 4, C.m.insertion path ⟨0, p⟩ b) + C.m.positiveStasheff path b = 0 at h
  rw [hc, zero_add] at h
  change C.m.positiveStasheff ![T, j X, j Y, j Z]
    ![Q.ι T (j X) a, Q.ι (j X) (j Y) f, Q.ι (j Y) (j Z) g] = 0 at h
  rw [positive_three] at h
  simp only [extend_one, extend_two, extend_three, ← map_add] at h
  have hz := Q.inclusion_injective T (j Z) (h.trans (map_zero _).symm)
  refine eq_of_add_eq_zero' (R := R) ?_
  rw [← hz]
  abel

/-- The binary component is a homotopy for preservation of composition. -/
theorem components_binary (X Y Z : O') (f : Q.hom (j X) (j Y)) (g : Q.hom (j Y) (j Z)) :
    D.components.first X Z (D.source.m.comp X Y Z f g) +
        D.components.second (X := X) (Y := Y) (Z := Z) (D.source.m.differential X Y f) g +
        D.components.second (X := X) (Y := Y) (Z := Z) f (D.source.m.differential Y Z g) =
      D.target.m.differential (D.obj X) (D.obj Z)
          (D.components.second (X := X) (Y := Y) (Z := Z) f g) +
        D.target.m.comp (D.obj X) (D.obj Y) (D.obj Z) (D.components.first X Y f)
          (D.components.first Y Z g) := by
  rw [source_comp, source_differential, source_differential,
    ParityDGCategory.toAInfinity_differential, ParityDGCategory.toAInfinity_comp]
  apply D.homExt
  intro a
  simp only [map_add, LinearMap.add_apply]
  rw [evalHom_d, evalHom_comp, first_eval, first_eval, first_eval, second_eval, second_eval,
    second_eval, second_eval]
  exact D.binary_identity X Y Z a f g

/-- The component of arity `n` has parity `1 - n`. -/
theorem components_degree {n : ℕ} (X : Fin (n + 1) → O') (p : Fin n → ZMod 2)
    (x : ∀ i : Fin n, (Q.pullback j).hom (X i.castSucc) (X i.succ))
    (hx : ∀ i, x i ∈ ((Q.pullback j).grading (X i.castSucc) (X i.succ)).piece (p i)) :
    D.components n X x ∈ ((MatrixFactorization.dgQuiver D.potential).grading (D.obj (X 0))
      (D.obj (X (Fin.last n)))).piece ((∑ i, p i) + (1 - n : ZMod 2)) := by
  rw [components, LinearMap.compMultilinearMap_apply]
  refine D.homOf_mem _ _ _ _ fun q y hy ↦ ?_
  have h := C.respectsGrading (n + 1) (Fin.cons D.torus (j ∘ X)) (Fin.cons q p)
    (Fin.cons y x) (fun i ↦ by
      refine Fin.cases ?_ (fun t ↦ ?_) i
      · exact hy
      · exact hx t)
  rw [Fin.sum_cons, ← C.localizedComponent_apply D.torus (j ∘ X) x y] at h
  convert h using 2
  all_goals first
    | rfl
    | (push_cast; ring)

end LocalizedMirrorData

end JainFirst.CurvedAInfinityCategory

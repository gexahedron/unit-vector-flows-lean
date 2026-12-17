module

public import JainFirst.AInfinityCohomology
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import all JainFirst.CurvedAInfinity
import all Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Tactic.FinCases

/-!
# Differential graded categories in characteristic two

The Hom modules have an internal parity grading. Their differential and composition define
an A∞ category by the unary and binary operations, with zero operations in other arities.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst

universe u v w

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O}

/-- A unital differential graded category on a parity-graded linear quiver. -/
structure ParityDGCategory (Q : ParityLinearQuiver.{u, v, w} K O) where
  /-- The odd differential on each Hom module. -/
  d (X Y : O) : Q.hom X Y →ₗ[K] Q.hom X Y
  /-- The differential has degree one. -/
  d_grade (X Y : O) {p : ZMod 2} {f : Q.hom X Y}
    (hf : f ∈ (Q.grading X Y).piece p) : d X Y f ∈ (Q.grading X Y).piece (p + 1)
  /-- The differential is square zero. -/
  d_sq (X Y : O) (f : Q.hom X Y) : d X Y (d X Y f) = 0
  /-- Composition in path order. -/
  comp (X Y Z : O) : Q.hom X Y →ₗ[K] Q.hom Y Z →ₗ[K] Q.hom X Z
  /-- Composition adds degrees. -/
  comp_grade (X Y Z : O) {p q : ZMod 2} {f : Q.hom X Y} {g : Q.hom Y Z}
    (hf : f ∈ (Q.grading X Y).piece p) (hg : g ∈ (Q.grading Y Z).piece q) :
    comp X Y Z f g ∈ (Q.grading X Z).piece (p + q)
  /-- The unsigned Leibniz rule in characteristic two. -/
  leibniz (X Y Z : O) (f : Q.hom X Y) (g : Q.hom Y Z) :
    d X Z (comp X Y Z f g) = comp X Y Z (d X Y f) g + comp X Y Z f (d Y Z g)
  /-- Composition is associative. -/
  assoc (W X Y Z : O) (f : Q.hom W X) (g : Q.hom X Y) (h : Q.hom Y Z) :
    comp W Y Z (comp W X Y f g) h = comp W X Z f (comp X Y Z g h)
  /-- The identity cochain. -/
  id (X : O) : Q.hom X X
  /-- The identity is even. -/
  id_grade (X : O) : id X ∈ (Q.grading X X).piece 0
  /-- The identity is closed. -/
  d_id (X : O) : d X X (id X) = 0
  /-- The identity acts on the source. -/
  id_comp (X Y : O) (f : Q.hom X Y) : comp X X Y (id X) f = f
  /-- The identity acts on the target. -/
  comp_id (X Y : O) (f : Q.hom X Y) : comp X Y Y f (id Y) = f

namespace ParityDGCategory

open ParityLinearQuiver.Operations

variable (D : ParityDGCategory Q)

private def unary {M : Fin 1 → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {N : Type v} [AddCommGroup N] [Module K N] :
    (M 0 →ₗ[K] N) →ₗ[K] MultilinearMap (RingHom.id K) M N where
  toFun d :=
    { toFun x := d (x 0)
      map_update_add' _ i _ _ := by
        obtain rfl := Fin.fin_one_eq_zero i
        simp
      map_update_smul' _ i _ _ := by
        obtain rfl := Fin.fin_one_eq_zero i
        simp }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

private def binary (X : Fin 3 → O) : Q.PathOperation (n := 2) X :=
  LinearMap.uncurryLeft (unary ∘ₗ D.comp (X 0) (X 1) (X 2))

private def operations : Q.Operations
  | 0, _ => 0
  | 1, X => unary (D.d (X 0) (X (Fin.last 1)))
  | 2, X => D.binary X
  | _ + 3, _ => 0

omit [CharP K 2] in
private theorem apply_one (X : Fin 2 → O) (x : ∀ i : Fin 1, Q.hom (X i.castSucc) (X i.succ)) :
    D.operations 1 X x = D.d (X 0) (X 1) (x 0) := rfl

omit [CharP K 2] in
private theorem apply_two (X : Fin 3 → O) (x : ∀ i : Fin 2, Q.hom (X i.castSucc) (X i.succ)) :
    D.operations 2 X x = D.comp (X 0) (X 1) (X 2) (x 0) (x 1) := by
  unfold operations binary
  rw [LinearMap.uncurryLeft_apply]
  rfl

omit [CharP K 2] in
private theorem differential_operations (X Y : O) : D.operations.differential X Y = D.d X Y := by
  ext x
  apply Q.inclusion_injective X Y
  rw [← extend_one, extend_apply, apply_one]
  exact congrArg ((Q.ι X Y) ∘ (D.d X Y)) (Q.π_ι X Y x)

omit [CharP K 2] in
private theorem comp_operations (X Y Z : O) : D.operations.comp X Y Z = D.comp X Y Z := by
  apply LinearMap.ext₂
  intro x y
  apply Q.inclusion_injective X Z
  rw [← extend_two, extend_apply, apply_two]
  change Q.ι X Z (D.comp X Y Z (Q.π X Y (Q.ι X Y x)) (Q.π Y Z (Q.ι Y Z y))) = _
  rw [Q.π_ι, Q.π_ι]

omit [CharP K 2] in
private theorem operations_grade : D.operations.RespectsGrading := by
  intro n X p x hx
  match n with
  | 0 => exact Submodule.zero_mem _
  | 1 =>
    rw [apply_one, Fin.sum_univ_one]
    rw [show (2 - (1 : ℕ) : ZMod 2) = 1 by decide]
    exact D.d_grade (X 0) (X 1) (hx 0)
  | 2 =>
    rw [apply_two, Fin.sum_univ_two]
    rw [show (2 - (2 : ℕ) : ZMod 2) = 0 by decide, add_zero]
    exact D.comp_grade (X 0) (X 1) (X 2) (hx 0) (hx 1)
  | _ + 3 => exact Submodule.zero_mem _

omit [CharP K 2] in
private theorem extend_ge_three {n : ℕ} (hn : 3 ≤ n) (X : Fin (n + 1) → O)
    (x : Fin n → Q.ambient) : D.operations.extend X x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h : ∀ (n : ℕ) (hn : n = k + 3) (X : Fin (n + 1) → O)
      (x : Fin n → Q.ambient), D.operations.extend X x = 0 := by
    rintro _ rfl X x
    simp [extend_apply, operations]
  exact h _ (Nat.add_comm 3 k) X x

omit [CharP K 2] in
private theorem insert_ge_four {n : ℕ} (hn : 4 ≤ n) (X : Fin (n + 1) → O)
    (b : AInfinityBlock n) (hb : 0 < b.length) (x : Fin n → Q.ambient) :
    D.operations.insertion X b x = 0 := by
  have h := b.arity
  rcases le_or_gt 3 b.length with hl | hl
  · rw [insertion_apply, D.extend_ge_three hl, ← outerLinear_apply, map_zero]
  · have ho : 3 ≤ b.outerArity := by dsimp [AInfinityBlock.outerArity]; omega
    rw [insertion_apply, D.extend_ge_three ho]

omit [CharP K 2] in
private theorem positive_one (X Y : O) (f : Q.ambient) :
    D.operations.positiveStasheff ![X, Y] ![f] =
      D.operations.extend ![X, Y] ![D.operations.extend ![X, Y] ![f]] := by
  rw [positiveStasheff, Fin.sum_univ_one]
  change (∑ p : Fin 1, D.operations.insertion (n := 1) ![X, Y] ⟨1, p⟩ ![f]) = _
  rw [Fin.sum_univ_one]
  refine D.operations.insertion_eq (n := 1) (b := ⟨1, 0⟩) (I := ![X, Y]) (J := ![X, Y])
    (y := ![f]) (z := fun a ↦ ![a]) ?_ ?_ ?_ ?_
  all_goals
    try intro a
    funext i
    fin_cases i <;> rfl

private theorem positive_operations_zero {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)) :
    D.operations.positiveStasheff X (fun i ↦ Q.ι _ _ (x i)) = 0 := by
  match n with
  | 0 => simp [positiveStasheff]
  | 1 =>
    let a := fun i : Fin 1 ↦ Q.ι (X i.castSucc) (X i.succ) (x i)
    change D.operations.positiveStasheff X a = 0
    have hX : X = ![X 0, X 1] := by funext i; fin_cases i <;> rfl
    have ha : a = ![Q.ι (X 0) (X 1) (x 0)] := by funext i; fin_cases i; rfl
    conv_lhs => rw [ha]; arg 2; exact hX
    rw [D.positive_one]
    simp only [extend_one, differential_operations, D.d_sq, map_zero]
  | 2 =>
    let a := fun i : Fin 2 ↦ Q.ι (X i.castSucc) (X i.succ) (x i)
    change D.operations.positiveStasheff X a = 0
    have hX : X = ![X 0, X 1, X 2] := by funext i; fin_cases i <;> rfl
    have ha : a = ![Q.ι (X 0) (X 1) (x 0), Q.ι (X 1) (X 2) (x 1)] := by
      funext i
      fin_cases i <;> rfl
    have he (U V W : O) (f : Q.hom U V) (g : Q.hom V W) :
        D.comp U V W (D.d U V f) g + D.comp U V W f (D.d V W g) +
          D.d U W (D.comp U V W f g) = 0 := by
      rw [D.leibniz, ← two_smul K, CharTwo.two_eq_zero (R := K), zero_smul]
    conv_lhs => rw [ha]; arg 2; exact hX
    simp only [ParityLinearQuiver.Operations.positive_two, extend_one, extend_two,
      differential_operations, comp_operations, ← map_add]
    rw [he, map_zero]
  | 3 =>
    let a := fun i : Fin 3 ↦ Q.ι (X i.castSucc) (X i.succ) (x i)
    change D.operations.positiveStasheff X a = 0
    have hX : X = ![X 0, X 1, X 2, X 3] := by funext i; fin_cases i <;> rfl
    have ha : a = ![Q.ι (X 0) (X 1) (x 0), Q.ι (X 1) (X 2) (x 1),
        Q.ι (X 2) (X 3) (x 2)] := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [ha]; arg 2; exact hX
    have hz (V W : O) : D.operations.extend ![V, W] ![0] = 0 :=
      (D.operations.extend ![V, W]).map_coord_zero (0 : Fin 1) rfl
    simp only [ParityLinearQuiver.Operations.positive_three, extend_one, extend_two,
      D.extend_ge_three (n := 3) (by decide), hz, zero_add, add_zero,
      differential_operations, comp_operations, ← map_add, D.assoc]
    rw [← two_smul K, CharTwo.two_eq_zero (R := K), zero_smul, map_zero]
    simp
  | n + 4 =>
    unfold positiveStasheff
    exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun p _ ↦
      D.insert_ge_four (by omega) X ⟨s.succ, p⟩ (Nat.succ_pos _) _

/-- Regard a DG category as an uncurved A∞ category. -/
def toAInfinity : AInfinityCategory Q where
  m := D.operations
  respectsGrading := D.operations_grade
  curvature_zero _ := rfl
  stasheff n X := by
    apply MultilinearMap.ext
    intro x
    rw [zero_apply, stasheff_eq_positive _ _ _ (fun _ ↦ rfl)]
    exact D.positive_operations_zero X x

/-- The unary A∞ operation is the DG differential. -/
@[simp]
theorem toAInfinity_differential (X Y : O) : D.toAInfinity.m.differential X Y = D.d X Y :=
  D.differential_operations X Y

/-- The binary A∞ operation is DG composition. -/
@[simp]
theorem toAInfinity_comp (X Y Z : O) : D.toAInfinity.m.comp X Y Z = D.comp X Y Z :=
  D.comp_operations X Y Z

/-- The higher A∞ operations of a DG category vanish. -/
theorem toAInfinity_higher (n : ℕ) (X : Fin (n + 3 + 1) → O) : D.toAInfinity.m (n + 3) X = 0 :=
  by simp [toAInfinity, operations]

/-- The DG identities give cohomological units for its associated A∞ category. -/
def units : D.toAInfinity.CohomologicalUnits where
  cycle X := ⟨D.id X, by simp [D.d_id]⟩
  even X := D.id_grade X
  left X Y f := by
    rw [D.toAInfinity_comp]
    change D.comp X X Y (D.id X) f - (f : Q.hom X Y) ∈ _
    rw [D.id_comp, sub_self]
    exact Submodule.zero_mem _
  right X Y f := by
    rw [D.toAInfinity_comp]
    change D.comp X Y Y f (D.id Y) - (f : Q.hom X Y) ∈ _
    rw [D.comp_id, sub_self]
    exact Submodule.zero_mem _

end ParityDGCategory

section RestrictScalars

open CategoryTheory

variable {R : Type w} [CommRing R] {K : Type*} [CommRing K] [Algebra K R]
  {O : Type u} (Q : ParityLinearQuiver.{u, v, w} R O)

local notation "res" => ModuleCat.restrictScalars (algebraMap K R)

private def restrictedGrading (M : ModuleCat.{v} R)
    (G : TauCeti.InternalGrading R M (ZMod 2)) :
    TauCeti.InternalGrading K ((res).obj M) (ZMod 2) where
  piece p :=
    { carrier := {x : (res).obj M | (show M from x) ∈ G.piece p}
      zero_mem' := (G.piece p).zero_mem
      add_mem' := (G.piece p).add_mem
      smul_mem' r _ hx := (G.piece p).smul_mem (algebraMap K R r) hx }
  isInternal := G.isInternal

/-- Restrict the coefficients on each Hom module and preserve its grading. -/
def ParityLinearQuiver.restrictScalars :
    ParityLinearQuiver K O :=
  ParityLinearQuiver.ofHom (fun X Y ↦ (res).obj (Q.hom X Y))
    (fun X Y ↦ restrictedGrading (Q.hom X Y) (Q.grading X Y))

private def restrictBilinear {X Y Z : ModuleCat.{v} R} (f : X →ₗ[R] Y →ₗ[R] Z) :
    (res).obj X →ₗ[K] (res).obj Y →ₗ[K] (res).obj Z where
  toFun x := ((res).map (ModuleCat.ofHom (f x))).hom
  map_add' x y := by
    ext z
    exact LinearMap.map_add₂ f x y z
  map_smul' r x := by
    ext z
    change f ((algebraMap K R r) • x) z = (algebraMap K R r) • f x z
    exact LinearMap.map_smul₂ f (algebraMap K R r) x z

/-- Restrict a parity DG category along a coefficient algebra map. In the localized mirror
construction this regards complexes over the critical completion as enriched over the field. -/
def ParityDGCategory.restrictScalars [CharP R 2] [CharP K 2]
    (D : ParityDGCategory Q) : ParityDGCategory (Q.restrictScalars (K := K)) where
  d X Y := ((res).map (ModuleCat.ofHom (D.d X Y))).hom
  d_grade X Y {p f} hf := by
    change (show Q.hom X Y from f) ∈ (Q.grading X Y).piece p at hf
    change D.d X Y f ∈ (Q.grading X Y).piece (p + 1)
    exact D.d_grade X Y hf
  d_sq := D.d_sq
  comp X Y Z := restrictBilinear (D.comp X Y Z)
  comp_grade X Y Z {p q f g} hf hg := by
    change (show Q.hom X Y from f) ∈ (Q.grading X Y).piece p at hf
    change (show Q.hom Y Z from g) ∈ (Q.grading Y Z).piece q at hg
    change D.comp X Y Z f g ∈ (Q.grading X Z).piece (p + q)
    exact D.comp_grade X Y Z hf hg
  leibniz := D.leibniz
  assoc := D.assoc
  id := D.id
  id_grade X := by
    change D.id X ∈ (Q.grading X X).piece 0
    exact D.id_grade X
  d_id := D.d_id
  id_comp := D.id_comp
  comp_id := D.comp_id

end RestrictScalars

end JainFirst

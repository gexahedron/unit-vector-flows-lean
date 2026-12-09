module

public import JainFirst.BarSuffixEquationsCoordinates
public import JainFirst.HochschildBarClosedOpen
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityBarSuffix

/-!
# Strict units in the finite suffix equations

The incoming and outgoing equations use mixed Hom spaces. Thus an endomorphism-algebra
strict unit alone is insufficient: its binary laws must hold on both mixed modules,
and its higher vanishing law must hold on paths with arbitrary endpoints. The precise
equations used below are stated as a predicate on the proposed unit at `A`.
-/

public noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (A : O)

/-- Strict-unit equations at `A`, including the mixed binary laws and higher operations.
The last equation is expressed in the common ambient module to avoid dependent casts. -/
def StrictUnitEquations (unit : Q.hom A A) : Prop :=
  unit ∈ (Q.grading A A).piece 0 ∧ C.m.differential A A unit = 0 ∧
    (∀ (B : O) (f : Q.hom A B), C.m.comp A A B unit f = f) ∧
    (∀ (B : O) (f : Q.hom B A), C.m.comp B A A f unit = f) ∧
    ∀ (n : ℕ), 3 ≤ n → ∀ (p : Fin (n + 1) → O) (x : Fin n → Q.ambient)
      (i : Fin n), p i.castSucc = A → p i.succ = A → x i = Q.ι A A unit →
        C.m.extend p x = 0

/-- The mixed strict-unit equations imply the existing endomorphism-algebra unit equations. -/
def endomorphismStrictUnit {R : Type v} [Field R] [CharP R 2]
    {Q' : ParityLinearQuiver.{u, v, v} R O} (C' : AInfinityCategory Q')
    (unit : Q'.hom A A) (h : StrictUnitEquations C' A unit) :
    JainFirst.HochschildBar.StrictUnit C' A where
  unit := unit
  even := h.1
  closed := h.2.1
  left := h.2.2.1 A
  right := h.2.2.2.1 A
  higher n hn x i hi := by
    apply Q'.inclusion_injective A A
    rw [map_zero]
    have hm := C'.m.extend_included (fun _ : Fin (n + 1) ↦ A) x
    rw [← hm]
    exact h.2.2.2.2 n hn (fun _ ↦ A) (fun j ↦ Q'.ι A A (x j)) i rfl rfl
      (congrArg (Q'.ι A A) hi)

section Multilinear

variable {M E : Type*} [AddCommMonoid M] [Module K M]
  [AddCommMonoid E] [Module K E] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [CharP K 2] [Fintype ι] in
/-- Scalar multiples of a vanishing input can be removed from any prescribed set of slots. -/
theorem multilinear_remove_unit (F : (ι → M) →ₘₗ[K] E)
    (unit : M) (slots : Finset ι)
    (hunit : ∀ i ∈ slots, ∀ x : ι → M, x i = unit → F x = 0)
    (a : ι → K) (x : ι → M) :
    F (slots.piecewise (fun i ↦ a i • unit + x i) x) = F x := by
  classical
  change F (slots.piecewise ((fun i ↦ a i • unit) + x) x) = F x
  rw [F.map_piecewise_add (fun i ↦ a i • unit) x slots]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro s hs hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hislots := (Finset.mem_powerset.mp hs) hi
    let y := s.piecewise (fun j ↦ a j • unit) x
    have hy : y = Function.update y i (a i • unit) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp [y, hi]
      · rw [Function.update_of_ne hji]
    change F y = 0
    rw [hy, F.map_update_smul, hunit i hislots _ (Function.update_self ..), smul_zero]
  · simp

end Multilinear

/-- In arity at least three, adding scalar units in slots at `A` leaves an operation unchanged. -/
theorem higher_remove_scalar_units {unit : Q.hom A A} (h : StrictUnitEquations C A unit)
    {n : ℕ} (hn : 3 ≤ n) (p : Fin (n + 1) → O) (slots : Finset (Fin n))
    (hslots : ∀ i ∈ slots, p i.castSucc = A ∧ p i.succ = A)
    (a : Fin n → K) (x : Fin n → Q.ambient) :
    C.m.extend p
        (slots.piecewise (fun i ↦ a i • Q.ι A A unit + x i) x) = C.m.extend p x := by
  apply multilinear_remove_unit
  intro i hi y hy
  exact h.2.2.2.2 n hn p y i (hslots i hi).1 (hslots i hi).2 hy

/-- Higher operations on a path of suffix twisting entries only see the deletion entries. -/
theorem higher_suffixTwisting {unit : Q.hom A A} (h : StrictUnitEquations C A unit)
    (X Y : O) {N l n : ℕ}
    (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N)) (hn : 3 ≤ n)
    (p : Fin (n + 1) → Fin l) :
    C.m.extend (fun _ : Fin (n + 1) ↦ A)
        (fun i ↦ Q.ι A A (suffixTwisting X A Y C b unit (p i.castSucc) (p i.succ))) =
      C.m.extend (fun _ : Fin (n + 1) ↦ A)
        (fun i ↦ Q.ι A A (suffixDeletion X A Y b (p i.castSucc) (p i.succ))) := by
  have he := higher_remove_scalar_units C A h hn (fun _ : Fin (n + 1) ↦ A) Finset.univ
    (fun _ _ ↦ ⟨rfl, rfl⟩)
    (fun i ↦ suffixScalar C X A Y b (p i.castSucc) (p i.succ))
    (fun i ↦ Q.ι A A (suffixDeletion X A Y b (p i.castSucc) (p i.succ)))
  simpa only [Finset.piecewise_univ, suffixTwisting_eq, map_add, map_smul] using he

/-- The unary operation on a twisting entry is the unary operation on its deletion part. -/
theorem differential_suffixTwisting {unit : Q.hom A A} (h : StrictUnitEquations C A unit)
    (X Y : O) {N l : ℕ}
    (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N)) (i j : Fin l) :
    C.m.differential A A (suffixTwisting X A Y C b unit i j) =
      C.m.differential A A (suffixDeletion X A Y b i j) := by
  rw [suffixTwisting_eq, map_add, map_smul, h.2.1, smul_zero, zero_add]

/-- The binary operation on twisting entries has its four scalar/deletion terms. -/
theorem comp_suffixTwisting {unit : Q.hom A A} (h : StrictUnitEquations C A unit)
    (X Y : O) {N l : ℕ}
    (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N)) (i j k : Fin l) :
    C.m.comp A A A (suffixTwisting X A Y C b unit i j)
        (suffixTwisting X A Y C b unit j k) =
      (suffixScalar C X A Y b i j * suffixScalar C X A Y b j k) • unit +
        suffixScalar C X A Y b i j • suffixDeletion X A Y b j k +
        suffixScalar C X A Y b j k • suffixDeletion X A Y b i j +
        C.m.comp A A A (suffixDeletion X A Y b i j) (suffixDeletion X A Y b j k) := by
  simp only [suffixTwisting_eq, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, h.2.2.1 A, h.2.2.2.1 A, smul_add, smul_smul,
    mul_comm (suffixScalar C X A Y b j k)]
  abel

/-- In the summed binary term, the scalar square vanishes and the mixed terms are exactly
the checked suffix-prefix evaluation coefficient. -/
theorem sum_comp_suffixTwisting {unit : Q.hom A A} (h : StrictUnitEquations C A unit)
    (X Y : O) {N l : ℕ}
    (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N)) (i j : Fin l) :
    (∑ k, C.m.comp A A A (suffixTwisting X A Y C b unit i k)
        (suffixTwisting X A Y C b unit k j)) =
      rightCoordinate b j (evaluateSuffixPrefixes X A Y C N (b i)) +
        ∑ k, C.m.comp A A A (suffixDeletion X A Y b i k) (suffixDeletion X A Y b k j) := by
  simp only [comp_suffixTwisting C A h X Y b, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, suffixScalar_square, zero_smul, zero_add,
    suffixDeletion_differential]

end JainFirst.AInfinityCategory.TwoSidedBar

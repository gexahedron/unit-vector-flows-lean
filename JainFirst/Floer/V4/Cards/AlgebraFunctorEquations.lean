module

public import JainFirst.Floer.V4.CountFunctor
public import JainFirst.TwistedTransportCategory
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.LocalizedMirrorFunctorBlocks
import all JainFirst.TwistedTransportCategory

/-!
# Positive equations and parity functors

The mixed positive Stasheff equation splits into initial blocks containing the mixed
input and shifted blocks containing only source inputs. There is no nullary insertion
in this identity. A family of components satisfying the resulting positive functor
equations defines a parity functor, including its unary and binary equations.
-/

public noncomputable section

open scoped BigOperators
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V4.AlgebraFunctor

universe u v u' v' w

private theorem sum_positive_blocks_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : AInfinityBlock (n + 1) → M) :
    (∑ s : Fin (n + 1), ∑ p : Fin (n + 1 - (s.succ : ℕ) + 1), f ⟨s.succ, p⟩) =
      (∑ i : Fin (n + 1), f ⟨i.succ, 0⟩) +
        ∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
          f (AInfinityBlock.shift ⟨s.succ, p⟩) := by
  simp_rw [Fin.sum_univ_succ (n := n + 1 - _)]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hz : (∑ p : Fin (n + 1 - ((Fin.last n).succ : ℕ)),
      f ⟨(Fin.last n).succ, p.succ⟩) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    have := p.isLt
    simp only [Fin.val_succ, Fin.val_last, Nat.sub_self] at this
    omega
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine Fintype.sum_equiv (finCongr (by simp only [Fin.val_succ, Fin.val_castSucc]; omega))
    _ _ (fun p ↦ ?_)
  rfl

variable {R : Type w} [CommRing R] [CharP R 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} R O}

omit [CharP R 2] in
/-- Split the honest mixed equation into the module terms and the source terms. -/
theorem positiveStasheff_prepend (m : Q.Operations) (T : O) {n : ℕ}
    (X : Fin (n + 1) → O) (a : Q.ambient) (x : Fin n → Q.ambient) :
    m.positiveStasheff (Fin.cons T X) (Fin.cons a x) =
      (∑ i : Fin (n + 1),
        m.extend (Fin.cons T (suffixPath X i))
          (Fin.cons (m.extend (Fin.cons T (prefixPath X i))
            (Fin.cons a (prefixInputs x i))) (suffixInputs x i))) +
      ∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
        let b : AInfinityBlock n := ⟨s.succ, p⟩
        m.extend (Fin.cons T (b.outerPath X))
          (Fin.cons a (b.replaceInputs x (m.extend (b.innerPath X) (b.innerInputs x)))) := by
  unfold ParityLinearQuiver.Operations.positiveStasheff
  rw [sum_positive_blocks_succ
    (fun b ↦ m.insertion (Fin.cons T X) b (Fin.cons a x))]
  simp only [ParityLinearQuiver.Operations.insertion_cons_initial,
    ParityLinearQuiver.Operations.insertion_cons_shift]

private theorem neg_eq_self {N : Type*} [AddCommGroup N] [Module R N] (a : N) : -a = a := by
  rw [neg_eq_iff_add_eq_zero, ← two_smul R a, CharTwo.two_eq_zero, zero_smul]

/-- The positive mixed equation is precisely the right-module equation in every arity. -/
theorem positiveStasheff_prepend_zero_iff (m : Q.Operations) (T : O) {n : ℕ}
    (X : Fin (n + 1) → O) (a : Q.ambient) (x : Fin n → Q.ambient) :
    m.positiveStasheff (Fin.cons T X) (Fin.cons a x) = 0 ↔
      (∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
        let b : AInfinityBlock n := ⟨s.succ, p⟩
        m.extend (Fin.cons T (b.outerPath X))
          (Fin.cons a (b.replaceInputs x (m.extend (b.innerPath X) (b.innerInputs x))))) =
      ∑ i : Fin (n + 1),
        m.extend (Fin.cons T (suffixPath X i))
          (Fin.cons (m.extend (Fin.cons T (prefixPath X i))
            (Fin.cons a (prefixInputs x i))) (suffixInputs x i)) := by
  rw [positiveStasheff_prepend, add_comm, add_eq_zero_iff_eq_neg, neg_eq_self (R := R)]

/-- The two-input positive equation is the unary functor equation after currying. -/
theorem mixedUnary_chain_of_positive (m : Q.Operations) (T X Y : O)
    (a : Q.hom T X) (f : Q.hom X Y)
    (h : m.positiveStasheff ![T, X, Y] ![Q.ι T X a, Q.ι X Y f] = 0) :
    m.comp T X Y a (m.differential X Y f) =
      m.differential T Y (m.comp T X Y a f) +
        m.comp T X Y (m.differential T X a) f := by
  rw [ParityLinearQuiver.Operations.positive_two] at h
  simp only [ParityLinearQuiver.Operations.extend_one,
    ParityLinearQuiver.Operations.extend_two, ← map_add] at h
  have he := Q.inclusion_injective T Y (h.trans (map_zero _).symm)
  have hz : m.comp T X Y a (m.differential X Y f) +
      (m.differential T Y (m.comp T X Y a f) +
        m.comp T X Y (m.differential T X a) f) = 0 := by
    simpa only [add_assoc, add_comm, add_left_comm] using he
  exact (eq_neg_iff_add_eq_zero.mpr hz).trans (neg_eq_self (R := R) _)

/-- The three-input positive equation is the binary functor equation after currying. -/
theorem mixedBinary_identity_of_positive (m : Q.Operations) (T X Y Z : O)
    (a : Q.hom T X) (f : Q.hom X Y) (g : Q.hom Y Z)
    (h : m.positiveStasheff ![T, X, Y, Z]
      ![Q.ι T X a, Q.ι X Y f, Q.ι Y Z g] = 0) :
    m.comp T X Z a (m.comp X Y Z f g) +
        m.ternary a (m.differential X Y f) g +
        m.ternary a f (m.differential Y Z g) =
      m.differential T Z (m.ternary a f g) +
        m.ternary (m.differential T X a) f g +
        m.comp T Y Z (m.comp T X Y a f) g := by
  rw [ParityLinearQuiver.Operations.positive_three] at h
  simp only [ParityLinearQuiver.Operations.extend_one,
    ParityLinearQuiver.Operations.extend_two, ParityLinearQuiver.Operations.extend_three,
    ← map_add] at h
  have he := Q.inclusion_injective T Z (h.trans (map_zero _).symm)
  have hz : (m.comp T X Z a (m.comp X Y Z f g) +
      m.ternary a (m.differential X Y f) g + m.ternary a f (m.differential Y Z g)) +
      (m.differential T Z (m.ternary a f g) + m.ternary (m.differential T X a) f g +
        m.comp T Y Z (m.comp T X Y a f) g) = 0 := by
    simpa only [add_assoc, add_comm, add_left_comm] using he
  exact (eq_neg_iff_add_eq_zero.mpr hz).trans (neg_eq_self (R := R) _)

variable {O' : Type u'} {Q' : ParityLinearQuiver.{u', v', w} R O'}
  (C : AInfinityCategory Q) (D : AInfinityCategory Q')
  {f : O → O'} (g : FunctorComponents (Q := Q) (Q' := Q') f)

private theorem component_source_one (X Y : O) (a : Q.ambient) :
    g.sourceSum C ![X, Y] ![a] =
      g.extend ![X, Y] ![C.m.extend ![X, Y] ![a]] := by
  unfold FunctorComponents.sourceSum
  rw [Fin.sum_univ_one]
  let term (b : AInfinityBlock 1) := g.extend (b.outerPath ![X, Y])
    (b.replaceInputs ![a] (C.m.extend (b.innerPath ![X, Y]) (b.innerInputs ![a])))
  change (∑ p : Fin 1, term ⟨1, p⟩) = _
  rw [Fin.sum_univ_one]
  refine components_sourceTerm_eq g C (n := 1) (b := ⟨1, 0⟩)
    (I := ![X, Y]) (J := ![X, Y]) (y := ![a]) (z := fun b ↦ ![b]) ?_ ?_ ?_ ?_
  all_goals
    try intro b
    funext i
    fin_cases i <;> rfl

private theorem component_target_one (X Y : O) (a : Q.ambient) :
    g.targetSum D ![X, Y] ![a] =
      D.m.extend ![f X, f Y] ![g.extend ![X, Y] ![a]] := by
  let c : FunctorComponents.Cuts 1 1 := ⟨id, strictMono_id, rfl, rfl⟩
  unfold FunctorComponents.targetSum
  rw [Fin.sum_univ_one]
  change (∑ d : FunctorComponents.Cuts 1 1,
    D.m.extend (f ∘ ![X, Y] ∘ d.val) (fun e ↦
      g.extend ((FunctorComponents.block d e).innerPath ![X, Y])
        ((FunctorComponents.block d e).innerInputs ![a]))) = _
  rw [Fintype.sum_eq_single c fun d hd ↦ (hd (cuts_one_unique d c)).elim]
  have h : f ∘ ![X, Y] ∘ c.val = ![f X, f Y] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  congr 1
  funext i
  fin_cases i
  congr 1
  · congr 1
    funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j
    rfl

/-- Construct a parity functor from its degree law and honest positive equations.
The components themselves are supplied maps; no functor or unit witness is assumed. -/
@[expose]
def functorOfPositiveEquations
    (hdegree : ∀ {n : ℕ}, 0 < n → ∀ (X : Fin (n + 1) → O) (p : Fin n → ZMod 2)
      (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)),
      (∀ i, x i ∈ (Q.grading (X i.castSucc) (X i.succ)).piece (p i)) →
        g n X x ∈ (Q'.grading (f (X 0)) (f (X (Fin.last n)))).piece
          ((∑ i, p i) + (1 - n : ZMod 2)))
    (heq : ∀ {n : ℕ}, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, Q.hom (X i.castSucc) (X i.succ)),
      let a := fun i ↦ Q.ι (X i.castSucc) (X i.succ) (x i)
      g.sourceSum C X a = g.targetSum D X a) : C.ParityFunctor D where
  obj := f
  component := g
  degree := hdegree
  chain X Y x := by
    let a : ∀ i : Fin 1, Q.hom (![X, Y] i.castSucc) (![X, Y] i.succ) :=
      Fin.snoc (fun i ↦ i.elim0) x
    have h := heq (by decide : 0 < 1) ![X, Y] a
    have ha : (fun i : Fin 1 ↦ Q.ι (![X, Y] i.castSucc) (![X, Y] i.succ) (a i)) =
        ![Q.ι X Y x] := by funext i; fin_cases i; rfl
    rw [ha] at h
    dsimp only at h
    rw [component_source_one, component_target_one] at h
    simp only [ParityLinearQuiver.Operations.extend_one, components_extend_first] at h
    exact Q'.inclusion_injective _ _ h
  binary X Y Z x y := by
    let a : ∀ i : Fin 2, Q.hom (![X, Y, Z] i.castSucc) (![X, Y, Z] i.succ) :=
      Fin.cons x (Fin.snoc (fun i ↦ i.elim0) y)
    have h := heq (by decide : 0 < 2) ![X, Y, Z] a
    have ha : (fun i : Fin 2 ↦ Q.ι (![X, Y, Z] i.castSucc) (![X, Y, Z] i.succ) (a i)) =
        ![Q.ι X Y x, Q.ι Y Z y] := by funext i; fin_cases i <;> rfl
    rw [ha] at h
    dsimp only at h
    rw [components_sourceSum_two, components_targetSum_two] at h
    simp only [ParityLinearQuiver.Operations.extend_one, ParityLinearQuiver.Operations.extend_two,
      components_extend_first, components_extend_second, ← map_add] at h
    have h' := Q'.inclusion_injective _ _ h
    rw [← h']
    abel
  higher hn X x := heq (by omega) X x

end JainFirst.Floer.V4.AlgebraFunctor

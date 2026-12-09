module

public import JainFirst.LocalizedMirrorFunctor
import all JainFirst.CurvedAInfinity
import all JainFirst.ParityAInfinityFunctor
import all JainFirst.ParityDGCategory
import Mathlib.Tactic.FinCases

/-!
# The higher equations of the localized mirror functor

The curved Stasheff identity on a path with the mixed input in front splits into the
insertions after the mixed input, which give the source side of the A∞ functor equation,
and the insertions of the initial blocks, which give the target side. The curvature of `T`
contributes only through the strict unit, where it vanishes.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti

namespace JainFirst.CurvedAInfinityCategory

universe u v

variable {R : Type v} [CommRing R] [CharP R 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, v} R O}

open ParityLinearQuiver.Operations

open AInfinityCategory.FunctorComponents in
/-- The two ends and the interior of `Fin (n + 1)`. -/
theorem sum_fin_ends {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (g : Fin (n + 1) → M) :
    ∑ i, g i = g 0 + g (Fin.last n) +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ 0 ∧ i ≠ Fin.last n), g i := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin (n + 1) ↦ i ≠ 0 ∧ i ≠ Fin.last n), add_comm]
  congr 1
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by
    rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  have h : Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬(i ≠ 0 ∧ i ≠ Fin.last n)) =
      {0, Fin.last n} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rw [h, Finset.sum_pair h0]

/-- There is exactly one decomposition of a path into one block. -/
theorem cuts_one_card {n : ℕ} (hn : 1 ≤ n)
    [Fintype (AInfinityCategory.FunctorComponents.Cuts n 1)] :
    Fintype.card (AInfinityCategory.FunctorComponents.Cuts n 1) = 1 := by
  refine Fintype.card_eq_one_iff.mpr ⟨⟨![0, Fin.last n], ?_, rfl, rfl⟩, fun c ↦ ?_⟩
  · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    fin_cases i
    simp only [Fin.lt_def]
    simp
    omega
  · apply Subtype.ext
    funext i
    fin_cases i
    · exact c.2.2.1
    · exact c.2.2.2

/-- Decompositions into two blocks are indexed by the interior cut point. -/
theorem sum_cuts_two {M : Type*} [AddCommMonoid M] {n : ℕ}
    [Fintype (AInfinityCategory.FunctorComponents.Cuts n 2)] (g : Fin (n + 1) → M) :
    ∑ c : AInfinityCategory.FunctorComponents.Cuts n 2, g (c.val 1) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ 0 ∧ i ≠ Fin.last n), g i := by
  refine Finset.sum_bij (fun c _ ↦ c.val 1) (fun c _ ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_)
    (fun i hi ↦ ?_) (fun c _ ↦ rfl)
  · have h01 : c.val 0 < c.val 1 := c.2.1 (by decide : (0 : Fin 3) < 1)
    have h12 : c.val 1 < c.val 2 := c.2.1 (by decide : (1 : Fin 3) < 2)
    have h0 : c.val 0 = 0 := c.2.2.1
    have h2 : c.val 2 = Fin.last n := c.2.2.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have := Fin.lt_def.mp h01
      rw [h0, h] at this
      exact lt_irrefl _ this
    · intro h
      have := Fin.lt_def.mp h12
      rw [h2, h] at this
      exact lt_irrefl _ this
  · apply Subtype.ext
    funext k
    fin_cases k
    · exact c₁.2.2.1.trans c₂.2.2.1.symm
    · exact h
    · exact c₁.2.2.2.trans c₂.2.2.2.symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨![0, i, Fin.last n], ?_, rfl, rfl⟩, Finset.mem_univ _, rfl⟩
    refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
    fin_cases k
    · simpa [Fin.pos_iff_ne_zero] using hi.1
    · simpa [Fin.lt_last_iff_ne_last] using hi.2

private theorem eq_of_add_eq_zero' {M : Type*} [AddCommGroup M] [Module R M] {a b : M}
    (h : a + b = 0) : a = b := by
  have hb : -b = b := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R, CharTwo.two_eq_zero (R := R), zero_smul]
  exact (eq_neg_of_add_eq_zero_left h).trans hb

/-- A sum over `Fin (m + 3)` whose terms vanish from the third one on. -/
theorem sum_fin_two_terms {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin (m + 3) → M)
    (h : ∀ k : Fin (m + 1), f k.succ.succ = 0) : ∑ k, f k = f 0 + f 1 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero (fun k _ ↦ h k), add_zero]
  rfl

theorem cuts_one_card' {n k : ℕ} (hk : k = 0) (hn : 1 ≤ n)
    [Fintype (AInfinityCategory.FunctorComponents.Cuts n (k + 1))] :
    Fintype.card (AInfinityCategory.FunctorComponents.Cuts n (k + 1)) = 1 := by
  subst hk
  exact cuts_one_card hn

theorem sum_cuts_two' {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k = 1)
    [Fintype (AInfinityCategory.FunctorComponents.Cuts n (k + 1))] (g : Fin (n + 1) → M) :
    ∑ c : AInfinityCategory.FunctorComponents.Cuts n (k + 1), g (c.val ⟨1, by omega⟩) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ 0 ∧ i ≠ Fin.last n), g i := by
  subst hk
  exact sum_cuts_two g

namespace LocalizedMirrorData

variable {C : CurvedAInfinityCategory Q} {O' : Type u} {j : O' → O}
  (D : LocalizedMirrorData C j)

/-- The insertion of an initial block of length `i + 1`, containing the mixed input. -/
@[expose]
def initialTerm {n : ℕ} (X : Fin (n + 1) → O') (x : Fin n → Q.ambient) (a : D.Mixed (X 0))
    (i : Fin (n + 1)) : Q.ambient :=
  C.m.extend (Fin.cons D.torus (suffixPath (j ∘ X) i))
    (Fin.cons (C.m.extend (Fin.cons D.torus (prefixPath (j ∘ X) i))
      (Fin.cons (Q.ι D.torus (j (X 0)) a) (prefixInputs x i))) (suffixInputs x i))

/-- The insertion of a block after the mixed input. -/
@[expose]
def shiftedTerm {n : ℕ} (X : Fin (n + 1) → O') (x : Fin n → Q.ambient) (a : D.Mixed (X 0))
    (b : AInfinityBlock n) : Q.ambient :=
  C.m.extend (Fin.cons D.torus (b.outerPath (j ∘ X)))
    (Fin.cons (Q.ι D.torus (j (X 0)) a)
      (b.replaceInputs x (C.m.extend (b.innerPath (j ∘ X)) (b.innerInputs x))))

/-- The curved Stasheff identity on the path `T, X₀, …, Xₙ`, for `n ≥ 1`. -/
theorem stasheff_prepend {n : ℕ} (hn : 1 ≤ n) (X : Fin (n + 1) → O')
    (x : ∀ i : Fin n, Q.hom (j (X i.castSucc)) (j (X i.succ))) (a : D.Mixed (X 0)) :
    ∑ i, D.initialTerm X (fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i)) a i +
      ∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
        D.shiftedTerm X (fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i)) a ⟨s.succ, p⟩ =
      0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let a' : Fin (k + 1) → Q.ambient := fun i ↦ Q.ι (j (X i.castSucc)) (j (X i.succ)) (x i)
  let y : ∀ i : Fin (k + 2), Q.hom ((Fin.cons D.torus (j ∘ X) : Fin (k + 3) → O) i.castSucc)
      ((Fin.cons D.torus (j ∘ X) : Fin (k + 3) → O) i.succ) := Fin.cons a x
  have hS := DFunLike.congr_fun (C.stasheff (k + 2) (Fin.cons D.torus (j ∘ X))) y
  rw [stasheff_apply, zero_apply] at hS
  have hin : (fun i : Fin (k + 2) ↦
      Q.ι ((Fin.cons D.torus (j ∘ X) : Fin (k + 3) → O) i.castSucc)
      ((Fin.cons D.torus (j ∘ X) : Fin (k + 3) → O) i.succ) (y i)) =
      Fin.cons (Q.ι D.torus (j (X 0)) a) a' := by
    funext i
    refine Fin.cases ?_ (fun t ↦ ?_) i <;> rfl
  rw [hin, sum_blocks_succ, Fin.sum_univ_succ, insertion_cons_curvature] at hS
  have hcurv : C.m.extend (Fin.cons D.torus (Fin.cons D.torus (j ∘ X)))
      (Fin.cons (Q.ι D.torus D.torus (C.m.curvature D.torus))
        (Fin.cons (Q.ι D.torus (j (X 0)) a) a')) = 0 := by
    rw [D.curvature_torus, map_smul]
    have hupd : (Fin.cons (D.potential • Q.ι D.torus D.torus D.unit)
        (Fin.cons (Q.ι D.torus (j (X 0)) a) a') : Fin (k + 3) → Q.ambient) =
        Function.update (Fin.cons (Q.ι D.torus D.torus D.unit)
          (Fin.cons (Q.ι D.torus (j (X 0)) a) a')) 0
          (D.potential • Q.ι D.torus D.torus D.unit) :=
      (Fin.update_cons_zero _ _ _).symm
    rw [hupd, MultilinearMap.map_update_smul, Fin.update_cons_zero, RingHom.id_apply,
      D.unit_higher k X a x, smul_zero]
  rw [hcurv, zero_add] at hS
  have hini : ∑ i : Fin (k + 2),
      C.m.insertion (Fin.cons D.torus (j ∘ X)) ⟨i.succ, 0⟩
        (Fin.cons (Q.ι D.torus (j (X 0)) a) a') = ∑ i, D.initialTerm X a' a i := by
    simp only [insertion_cons_initial]
    rfl
  have hsh : ∑ b : AInfinityBlock (k + 1),
      C.m.insertion (Fin.cons D.torus (j ∘ X)) b.shift (Fin.cons (Q.ι D.torus (j (X 0)) a) a') =
      ∑ s : Fin (k + 1), ∑ p : Fin (k + 1 - (s.succ : ℕ) + 1),
        D.shiftedTerm X a' a ⟨s.succ, p⟩ := by
    simp only [insertion_cons_shift]
    rw [Fintype.sum_sigma, Fin.sum_univ_succ]
    refine (congrArg (· + _) (Finset.sum_eq_zero fun p _ ↦
      C.m.extend_cons_curvature_zero D.torus (j ∘ X) _ a' p
        (fun t ↦ D.curvature_obj (X t)))).trans ?_
    rw [zero_add]
    rfl
  rw [hini, hsh] at hS
  exact hS


/-- The decomposition into two blocks at `i` evaluates to the initial insertion of
length `i + 1`. -/
private theorem evAmb_cut_two {n : ℕ} (X : Fin (n + 1) → O') (a' : Fin n → Q.ambient)
    (a : D.Mixed (X 0)) (c : AInfinityCategory.FunctorComponents.Cuts n 2) :
    D.evAmb (X 0) (X (Fin.last n)) a (D.target.m.extend (D.obj ∘ X ∘ c.val) (fun i ↦
      D.components.extend ((AInfinityCategory.FunctorComponents.block c i).innerPath X)
        ((AInfinityCategory.FunctorComponents.block c i).innerInputs a'))) =
      D.initialTerm X a' a (c.val 1) := by
  have e0 : (c.val 0 : ℕ) = 0 := congrArg Fin.val c.2.2.1
  have e2 : (c.val 2 : ℕ) = n := congrArg Fin.val c.2.2.2
  have e01 : (c.val 0 : ℕ) < c.val 1 := c.2.1 (by decide : (0 : Fin 3) < 1)
  have e12 : (c.val 1 : ℕ) < c.val 2 := c.2.1 (by decide : (1 : Fin 3) < 2)
  rw [D.evAmb_target_two (X ∘ c.val) (congrArg X c.2.2.1) (congrArg X c.2.2.2)]
  have h10 : (AInfinityCategory.FunctorComponents.block c 0).innerPath X 0 = X 0 :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
        Fin.castSucc_zero, Fin.val_zero]
      omega))
  have h11 : (AInfinityCategory.FunctorComponents.block c 0).innerPath X (Fin.last _) =
      (X ∘ c.val) 1 :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start,
        AInfinityBlock.length,
        Fin.val_mk, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_last]
      omega))
  have h20 : (AInfinityCategory.FunctorComponents.block c 1).innerPath X 0 = (X ∘ c.val) 1 :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
        Fin.castSucc_one, Fin.val_zero]
      omega))
  have h21 : (AInfinityCategory.FunctorComponents.block c 1).innerPath X (Fin.last _) =
      X (Fin.last n) :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start,
        AInfinityBlock.length,
        Fin.val_mk, Fin.castSucc_one, Fin.succ_one_eq_two, Fin.val_last]
      omega))
  rw [D.evAmb_extend _ _ h20 h21, D.evAmb_extend _ _ h10 h11,
    C.m.ι_π_extend (A := D.torus) (B := j ((X ∘ c.val) 1))
      (Fin.cons D.torus (j ∘ (AInfinityCategory.FunctorComponents.block c 0).innerPath X))
      (Fin.cons (Q.ι D.torus (j (X 0)) a)
        ((AInfinityCategory.FunctorComponents.block c 0).innerInputs a')) rfl (congrArg j h11)]
  have hl1 : (AInfinityCategory.FunctorComponents.block c 0).length = (c.val 1 : ℕ) := by
    simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.length, Fin.castSucc_zero,
      Fin.succ_zero_eq_one]
    omega
  have hl2 : (AInfinityCategory.FunctorComponents.block c 1).length = n - (c.val 1 : ℕ) := by
    simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.length, Fin.castSucc_one,
      Fin.succ_one_eq_two]
    omega
  have hin : C.m.extend
      (Fin.cons D.torus (j ∘ (AInfinityCategory.FunctorComponents.block c 0).innerPath X))
      (Fin.cons (Q.ι D.torus (j (X 0)) a)
        ((AInfinityCategory.FunctorComponents.block c 0).innerInputs a')) =
      C.m.extend (Fin.cons D.torus (prefixPath (j ∘ X) (c.val 1)))
        (Fin.cons (Q.ι D.torus (j (X 0)) a) (prefixInputs a' (c.val 1))) :=
    C.m.extend_cons_congr hl1 D.torus
      (fun t ↦ congrArg (fun i ↦ j (X i)) (Fin.ext (by
        simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
          Fin.val_cast,
          Fin.castSucc_zero]
        omega))) _
      (fun t ↦ congrArg a' (Fin.ext (by
        simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
          Fin.val_cast,
          Fin.castSucc_zero]
        omega)))
  rw [hin]
  exact C.m.extend_cons_congr hl2 D.torus
    (fun t ↦ congrArg (fun i ↦ j (X i)) (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
        Fin.val_cast,
        Fin.castSucc_one]))) _
    (fun t ↦ congrArg a' (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
        Fin.val_cast,
        Fin.castSucc_one])))

/-- The decomposition into one block evaluates to the two extreme initial insertions. -/
private theorem evAmb_cut_one {n : ℕ} (hn : 1 ≤ n) (X : Fin (n + 1) → O')
    (a' : Fin n → Q.ambient) (a : D.Mixed (X 0))
    (c : AInfinityCategory.FunctorComponents.Cuts n 1) :
    D.evAmb (X 0) (X (Fin.last n)) a (D.target.m.extend (D.obj ∘ X ∘ c.val) (fun i ↦
      D.components.extend ((AInfinityCategory.FunctorComponents.block c i).innerPath X)
        ((AInfinityCategory.FunctorComponents.block c i).innerInputs a'))) =
      D.initialTerm X a' a (Fin.last n) + D.initialTerm X a' a 0 := by
  have e0 : (c.val 0 : ℕ) = 0 := congrArg Fin.val c.2.2.1
  have e1 : (c.val 1 : ℕ) = n := congrArg Fin.val c.2.2.2
  rw [D.evAmb_target_one (X ∘ c.val) (congrArg X c.2.2.1) (congrArg X c.2.2.2)]
  have h0 : (AInfinityCategory.FunctorComponents.block c 0).innerPath X 0 = X 0 :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
        Fin.castSucc_zero, Fin.val_zero]
      omega))
  have h1 : (AInfinityCategory.FunctorComponents.block c 0).innerPath X (Fin.last _) =
      X (Fin.last n) :=
    congrArg X (Fin.ext (by
      simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start,
        AInfinityBlock.length,
        Fin.val_mk, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_last]
      omega))
  rw [D.evAmb_extend _ _ h0 h1, D.evAmb_extend _ _ h0 h1]
  have hl : (AInfinityCategory.FunctorComponents.block c 0).length = n := by
    simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.length, Fin.castSucc_zero,
      Fin.succ_zero_eq_one]
    omega
  congr 1
  · have hin : C.m.extend
        (Fin.cons D.torus (j ∘ (AInfinityCategory.FunctorComponents.block c 0).innerPath X))
        (Fin.cons (Q.ι D.torus (j (X 0)) a)
          ((AInfinityCategory.FunctorComponents.block c 0).innerInputs a')) =
        C.m.extend (Fin.cons D.torus (prefixPath (j ∘ X) (Fin.last n)))
          (Fin.cons (Q.ι D.torus (j (X 0)) a) (prefixInputs a' (Fin.last n))) :=
      C.m.extend_cons_congr (by rw [hl, Fin.val_last]) D.torus
        (fun t ↦ congrArg (fun i ↦ j (X i)) (Fin.ext (by
          simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
            Fin.val_cast,
            Fin.castSucc_zero]
          omega))) _
        (fun t ↦ congrArg a' (Fin.ext (by
          simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
            Fin.val_cast,
            Fin.castSucc_zero]
          omega)))
    rw [hin]
    exact (C.m.extend_cons_congr (k := n - (Fin.last n : ℕ)) (k' := 0) (by simp) D.torus
      (Y' := ![j (X (Fin.last n))])
      (fun t ↦ by
        have ht := t.isLt
        simp only [Fin.val_last, Nat.sub_self, zero_add, Nat.lt_one_iff] at ht
        simp only [suffixPath, Function.comp_apply, Matrix.cons_val_fin_one]
        exact congrArg (fun i ↦ j (X i)) (Fin.ext (by simp only [Fin.val_last]; omega))) _
      (fun t ↦ by
        have ht := t.isLt
        simp only [Fin.val_last, Nat.sub_self] at ht
        omega)).symm
  · rw [← extend_one]
    have hin : C.m.extend (Fin.cons D.torus (prefixPath (j ∘ X) 0))
        (Fin.cons (Q.ι D.torus (j (X 0)) a) (prefixInputs a' 0)) =
        C.m.extend ![D.torus, j (X 0)] ![Q.ι D.torus (j (X 0)) a] :=
      C.m.extend_cons_congr (k' := 0) (by simp) D.torus (Y' := ![j (X 0)])
        (fun t ↦ by
          have ht := t.isLt
          simp only [Fin.val_zero, zero_add, Nat.lt_one_iff] at ht
          simp only [prefixPath, Function.comp_apply, Matrix.cons_val_fin_one]
          exact congrArg (fun i ↦ j (X i)) (Fin.ext (by simp only [Fin.val_zero]; omega))) _
        (fun t ↦ by
          have ht := t.isLt
          simp only [Fin.val_zero] at ht
          omega)
    unfold initialTerm
    rw [hin]
    exact C.m.extend_cons_congr (by rw [hl, Fin.val_zero, Nat.sub_zero]) D.torus
      (fun t ↦ congrArg (fun i ↦ j (X i)) (Fin.ext (by
        simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
          Fin.val_cast,
          Fin.castSucc_zero, Fin.val_zero]
        omega))) _
      (fun t ↦ congrArg a' (Fin.ext (by
        simp only [AInfinityCategory.FunctorComponents.block, AInfinityBlock.start, Fin.val_mk,
          Fin.val_cast,
          Fin.castSucc_zero, Fin.val_zero]
        omega)))

private theorem evAmb_cut_one' {n k : ℕ} (hk : k = 0) (hn : 1 ≤ n) (X : Fin (n + 1) → O')
    (a' : Fin n → Q.ambient) (a : D.Mixed (X 0))
    (c : AInfinityCategory.FunctorComponents.Cuts n (k + 1)) :
    D.evAmb (X 0) (X (Fin.last n)) a (D.target.m.extend (D.obj ∘ X ∘ c.val) (fun i ↦
      D.components.extend ((AInfinityCategory.FunctorComponents.block c i).innerPath X)
        ((AInfinityCategory.FunctorComponents.block c i).innerInputs a'))) =
      D.initialTerm X a' a (Fin.last n) + D.initialTerm X a' a 0 := by
  subst hk
  exact D.evAmb_cut_one hn X a' a c

private theorem evAmb_cut_two' {n k : ℕ} (hk : k = 1) (X : Fin (n + 1) → O')
    (a' : Fin n → Q.ambient) (a : D.Mixed (X 0))
    (c : AInfinityCategory.FunctorComponents.Cuts n (k + 1)) :
    D.evAmb (X 0) (X (Fin.last n)) a (D.target.m.extend (D.obj ∘ X ∘ c.val) (fun i ↦
      D.components.extend ((AInfinityCategory.FunctorComponents.block c i).innerPath X)
        ((AInfinityCategory.FunctorComponents.block c i).innerInputs a'))) =
      D.initialTerm X a' a (c.val ⟨1, by omega⟩) := by
  subst hk
  exact D.evAmb_cut_two X a' a c

/-- The A∞ functor equation of every arity `n ≥ 3`. -/
theorem components_higher {n : ℕ} (hn : 3 ≤ n) (X : Fin (n + 1) → O')
    (x : ∀ i : Fin n, (Q.pullback j).hom (X i.castSucc) (X i.succ)) :
    let a := fun i ↦ (Q.pullback j).ι (X i.castSucc) (X i.succ) (x i)
    D.components.sourceSum D.source X a = D.components.targetSum D.target X a := by
  intro a'
  apply D.eq_of_evAmb (P := X 0) (P' := X (Fin.last n))
  · simp only [AInfinityCategory.FunctorComponents.sourceSum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    exact D.ι_π_componentsExtend _ _
      (congrArg Prod.fst (AInfinityBlock.outer_endpoints ⟨s.succ, p⟩ X))
      (congrArg Prod.snd (AInfinityBlock.outer_endpoints ⟨s.succ, p⟩ X))
  · simp only [AInfinityCategory.FunctorComponents.targetSum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    exact ParityLinearQuiver.Operations.ι_π_extend D.target.m _ _
      (congrArg D.obj (congrArg X c.2.2.1)) (congrArg D.obj (congrArg X c.2.2.2))
  · intro a
    have hS := D.stasheff_prepend (by omega) X x a
    have hsrc : D.evAmb (X 0) (X (Fin.last n)) a (D.components.sourceSum D.source X a') =
        ∑ s : Fin n, ∑ p : Fin (n - (s.succ : ℕ) + 1),
          D.shiftedTerm X a' a ⟨s.succ, p⟩ := by
      simp only [AInfinityCategory.FunctorComponents.sourceSum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      exact D.evAmb_extend _ _
        (congrArg Prod.fst (AInfinityBlock.outer_endpoints ⟨s.succ, p⟩ X))
        (congrArg Prod.snd (AInfinityBlock.outer_endpoints ⟨s.succ, p⟩ X)) a
    have htgt : D.evAmb (X 0) (X (Fin.last n)) a (D.components.targetSum D.target X a') =
        ∑ i, D.initialTerm X a' a i := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simp only [AInfinityCategory.FunctorComponents.targetSum, map_sum]
      rw [sum_fin_two_terms, sum_fin_ends (by omega)]
      · congr 1
        · refine (Finset.sum_congr rfl fun c _ ↦
            D.evAmb_cut_one' (by simp) (by omega) X a' a c).trans ?_
          rw [Finset.sum_const, Finset.card_univ, cuts_one_card' (by simp) (by omega), one_smul,
            add_comm]
        · refine (Finset.sum_congr rfl fun c _ ↦ D.evAmb_cut_two' (by simp) X a' a c).trans ?_
          exact sum_cuts_two' (by simp) _
      · intro k
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [D.target_extend_ge_three (by rw [Fin.val_succ, Fin.val_succ]; omega), map_zero]
    rw [hsrc, htgt]
    rw [add_comm] at hS
    exact eq_of_add_eq_zero' (R := R) hS

/-- The localized mirror functor, from the curvature-zero objects to matrix factorizations. -/
def functor : AInfinityCategory.ParityFunctor D.source D.target where
  obj := D.obj
  component := D.components
  degree _ X p x hx := D.components_degree X p x hx
  chain := D.components_chain
  binary := D.components_binary
  higher hn X x := D.components_higher hn X x

/-- The localized mirror functor takes chosen units which are strict right units on mixed
cochains to the DG identities. -/
theorem functor_isCohomologicallyUnital (U : D.source.CohomologicalUnits)
    (hU : ∀ (P : O') (a : D.Mixed P),
      C.m.comp D.torus (j P) (j P) a (U.cycle P).val = a) :
    D.functor.IsCohomologicallyUnital U (MatrixFactorization.dgCategory D.potential).units := by
  intro P
  rw [AInfinityCategory.ParityFunctor.cohomologyMap_class]
  congr 1
  apply Subtype.ext
  change D.components.first P P (U.cycle P).val =
    (MatrixFactorization.dgCategory D.potential).id (D.obj P)
  apply D.homExt
  intro a
  rw [first_eval, evalHom_id, hU]

end LocalizedMirrorData

end JainFirst.CurvedAInfinityCategory

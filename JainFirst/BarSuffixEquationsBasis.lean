module

public import JainFirst.CurvedAInfinity
public import TauCeti.LinearAlgebra.Basis.Filtration
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Homogeneous bases adapted to finite filtrations

A homogeneous finite descending filtration can be split separately in each parity.
Collecting the two bases preserves homogeneity and the coordinate description of
every filtration term. This construction does not require the differential to vanish.
-/

public noncomputable section

open TauCeti Module

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe w v

variable {K : Type w} [Field K] {V : Type v} [AddCommMonoid V] [Module K V]
  [Module.Finite K V]

/-- Every finite homogeneous filtration admits a homogeneous basis with filtration weights.
Membership in a term is exactly the vanishing of all coordinates of smaller weight. -/
theorem exists_homogeneous_filtration_basis (G : InternalGrading K V (ZMod 2))
    (F : ℕ → Submodule K V) (hF : Antitone F) (hzero : F 0 = ⊤)
    (N : ℕ) (hN : F N = ⊥)
    (hhom : ∀ n p (x : V), x ∈ F n →
      (DirectSum.decompose G.piece x p : V) ∈ F n) :
    ∃ (l : ℕ) (b : Basis (Fin l) K V) (s : Fin l → ZMod 2) (weight : Fin l → ℕ),
      (∀ i, b i ∈ G.piece (s i)) ∧
      (∀ i, 0 < weight i ∧ weight i ≤ N) ∧
      ∀ n x, x ∈ F n ↔ ∀ i, weight i ≤ n → b.repr x i = 0 := by
  let := Module.addCommMonoidToAddCommGroup K (M := V)
  classical
  let P (p : ZMod 2) : ℕ → Submodule K (G.piece p) :=
    fun n ↦ (F n).comap (G.piece p).subtype
  have hP (p : ZMod 2) : Antitone (P p) :=
    fun a b hab ↦ Submodule.comap_mono (hF hab)
  have hPzero (p : ZMod 2) : P p 0 = ⊤ := by simp [P, hzero]
  have hPN (p : ZMod 2) : P p N = ⊥ := by
    simp [P, hN, Submodule.ker_subtype]
  choose bp wp hwp hmem using fun p ↦
    TauCeti.exists_basis_weight_of_antitone (P p) (hP p) (hPzero p) N (hPN p)
  let I := Σ p : ZMod 2, Fin (finrank K (G.piece p))
  let b : Basis I K V := G.isInternal.collectedBasis bp
  let w : I → ℕ := fun i ↦ wp i.1 i.2
  let project (p : ZMod 2) : V →ₗ[K] G.piece p :=
    DirectSum.component K _ _ p ∘ₗ (DirectSum.decomposeLinearEquiv G.piece).toLinearMap
  have hproject (p : ZMod 2) (x : V) :
      project p x = DirectSum.decompose G.piece x p := rfl
  have hcoord (p : ZMod 2) (i : Fin (finrank K (G.piece p))) (x : V) :
      b.repr x ⟨p, i⟩ = (bp p).repr (project p x) i := by
    have he : b.coord ⟨p, i⟩ = (bp p).coord i ∘ₗ project p := by
      apply G.linearMap_ext
      intro q y hy
      by_cases hqp : q = p
      · subst q
        have hd : DirectSum.decompose G.piece y p = ⟨y, hy⟩ :=
          Subtype.ext (DirectSum.decompose_of_mem_same G.piece hy)
        rw [LinearMap.comp_apply, hproject, hd]
        exact G.isInternal.collectedBasis_repr_of_mem bp hy
      · rw [LinearMap.comp_apply, hproject,
          show DirectSum.decompose G.piece y p = 0 from
            Subtype.ext (DirectSum.decompose_of_mem_ne G.piece hy hqp), map_zero]
        exact G.isInternal.collectedBasis_repr_of_mem_ne bp hqp hy
    exact LinearMap.congr_fun he x
  have hglobal (n : ℕ) (x : V) : x ∈ F n ↔ ∀ i, w i ≤ n → b.repr x i = 0 := by
    constructor
    · intro hx i hi
      rw [hcoord]
      exact (hmem i.1 n (project i.1 x)).mp (hhom n i.1 x hx) i.2 hi
    · intro hx
      have hp (p : ZMod 2) : (DirectSum.decompose G.piece x p : V) ∈ F n := by
        exact (hmem p n (project p x)).mpr fun i hi ↦ by
          rw [← hcoord]
          exact hx ⟨p, i⟩ hi
      rw [← DirectSum.sum_support_decompose G.piece x]
      exact Submodule.sum_mem _ fun p _ ↦ hp p
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨_, b.reindex e, (fun i ↦ (e.symm i).1), w ∘ e.symm, ?_, ?_, ?_⟩
  · intro i
    simpa only [Basis.reindex_apply, b] using
      G.isInternal.collectedBasis_mem bp (e.symm i)
  · intro i
    exact hwp _ _
  · intro n x
    rw [hglobal]
    constructor
    · intro hx i hi
      simpa using hx (e.symm i) hi
    · intro hx i hi
      simpa using hx (e i) (by simpa using hi)

private theorem exists_sorted_weights {l : ℕ} (w : Fin l → ℕ) :
    ∃ e : Equiv.Perm (Fin l), Monotone (w ∘ e) := by
  let key : Fin l → ℕ ×ₗ Fin l := fun i ↦ toLex (w i, i)
  have hkey : Function.Injective key := fun _ _ h ↦ congrArg (fun x ↦ (ofLex x).2) h
  let order := LinearOrder.lift' key hkey
  let e := @Fintype.orderIsoFinOfCardEq (Fin l) order inferInstance l (Fintype.card_fin l)
  refine ⟨e.toEquiv, fun i j h ↦ ?_⟩
  have he := e.map_rel_iff'.mpr h
  exact Prod.Lex.monotone_fst (key (e i)) (key (e j)) he

/-- The basis adapted to a homogeneous finite filtration can be ordered by increasing weight. -/
theorem exists_ordered_homogeneous_filtration_basis (G : InternalGrading K V (ZMod 2))
    (F : ℕ → Submodule K V) (hF : Antitone F) (hzero : F 0 = ⊤)
    (N : ℕ) (hN : F N = ⊥)
    (hhom : ∀ n p (x : V), x ∈ F n →
      (DirectSum.decompose G.piece x p : V) ∈ F n) :
    ∃ (l : ℕ) (b : Basis (Fin l) K V) (s : Fin l → ZMod 2) (weight : Fin l → ℕ),
      (∀ i, b i ∈ G.piece (s i)) ∧ Monotone weight ∧
      (∀ i, 0 < weight i ∧ weight i ≤ N) ∧
      ∀ n x, x ∈ F n ↔ ∀ i, weight i ≤ n → b.repr x i = 0 := by
  obtain ⟨l, b, s, w, hb, hw, hmem⟩ :=
    exists_homogeneous_filtration_basis G F hF hzero N hN hhom
  obtain ⟨e, he⟩ := exists_sorted_weights w
  refine ⟨l, b.reindex e.symm, s ∘ e, w ∘ e, ?_, he, fun i ↦ hw _, ?_⟩
  · intro i
    simpa only [Basis.reindex_apply, Equiv.symm_symm, Function.comp_apply] using hb (e i)
  · intro n x
    rw [hmem]
    constructor
    · intro hx i hi
      simpa only [Basis.repr_reindex_apply, Equiv.symm_symm] using hx (e i) hi
    · intro hx i hi
      simpa only [Basis.repr_reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply] using
        hx (e.symm i) (by simpa using hi)

omit [Module.Finite K V] in
/-- A map lowering the filtration is strictly triangular in a basis ordered by its weights. -/
theorem triangular_of_lowers_filtration {l : ℕ} (b : Basis (Fin l) K V)
    (F : ℕ → Submodule K V) (weight : Fin l → ℕ)
    (hweight : Monotone weight) (hpos : ∀ i, 0 < weight i)
    (hmem : ∀ n x, x ∈ F n ↔ ∀ i, weight i ≤ n → b.repr x i = 0)
    (d : Module.End K V) (hd : ∀ n x, x ∈ F n → d x ∈ F (n + 1))
    (i j : Fin l) (hji : j ≤ i) : b.repr (d (b i)) j = 0 := by
  classical
  have hb : b i ∈ F (weight i - 1) := by
    apply (hmem _ _).mpr
    intro k hk
    have hki : k ≠ i := by intro h; subst k; have := hpos i; omega
    simp [Basis.repr_self, Finsupp.single_eq_of_ne hki]
  have hdb := hd (weight i - 1) (b i) hb
  have h := hweight hji
  exact (hmem _ _).mp hdb j (by have := hpos i; omega)

section Refinement

omit [Module.Finite K V] in
/-- Insert the cycles between consecutive terms of a filtration preserved by a differential. -/
def squareZeroRefinement (L : ℕ → Submodule K V) (d : Module.End K V)
    (n : ℕ) : Submodule K V :=
  if n % 2 = 0 then L (n / 2)
  else L (n / 2 + 1) ⊔ (L (n / 2) ⊓ LinearMap.ker d)

omit [Module.Finite K V] in
/-- The even terms of the refinement are the original terms. -/
@[simp]
theorem squareZeroRefinement_even (L : ℕ → Submodule K V) (d : Module.End K V)
    (n : ℕ) : squareZeroRefinement L d (2 * n) = L n := by
  simp only [squareZeroRefinement, show 2 * n % 2 = 0 by omega,
    show 2 * n / 2 = n by omega, ite_true]

omit [Module.Finite K V] in
/-- An odd term consists of the next original term and the cycles in the previous term. -/
@[simp]
theorem squareZeroRefinement_odd (L : ℕ → Submodule K V) (d : Module.End K V)
    (n : ℕ) : squareZeroRefinement L d (2 * n + 1) =
      L (n + 1) ⊔ (L n ⊓ LinearMap.ker d) := by
  simp only [squareZeroRefinement, show (2 * n + 1) % 2 = 1 by omega,
    show (2 * n + 1) / 2 = n by omega, ite_false, Nat.one_ne_zero]

omit [Module.Finite K V] in
/-- Refining a descending filtration by cycles preserves its order. -/
theorem squareZeroRefinement_antitone (L : ℕ → Submodule K V) (hL : Antitone L)
    (d : Module.End K V) : Antitone (squareZeroRefinement L d) := by
  apply antitone_nat_of_succ_le
  intro n
  have hc : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hc with h | h <;> conv_lhs => rw [h]
  · conv_rhs => rw [h]
    rw [squareZeroRefinement_odd, squareZeroRefinement_even]
    exact sup_le (hL (by omega)) inf_le_left
  · conv_rhs => rw [h]
    rw [show 2 * (n / 2) + 1 + 1 = 2 * (n / 2 + 1) by omega,
      squareZeroRefinement_even, squareZeroRefinement_odd]
    exact le_sup_left

omit [Module.Finite K V] in
/-- A square-zero differential strictly lowers the refinement of every filtration it preserves. -/
theorem differential_lowers_squareZeroRefinement (L : ℕ → Submodule K V)
    (d : Module.End K V) (hd : d ∘ₗ d = 0)
    (hpres : ∀ n x, x ∈ L n → d x ∈ L n) (n : ℕ) (x : V)
    (hx : x ∈ squareZeroRefinement L d n) :
    d x ∈ squareZeroRefinement L d (n + 1) := by
  have hc : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hc with h | h
  · rw [h, squareZeroRefinement_even] at hx
    rw [h, squareZeroRefinement_odd]
    exact (le_sup_right : L (n / 2) ⊓ LinearMap.ker d ≤
      L (n / 2 + 1) ⊔ (L (n / 2) ⊓ LinearMap.ker d))
      ⟨hpres _ x hx, LinearMap.congr_fun hd x⟩
  · rw [h, squareZeroRefinement_odd] at hx
    rw [h, show 2 * (n / 2) + 1 + 1 = 2 * (n / 2 + 1) by omega,
      squareZeroRefinement_even]
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.mem_ker.mp hc.2, add_zero]
    exact hpres _ a ha

omit [Module.Finite K V] in
/-- The refined filtration remains homogeneous when the original filtration and differential
are homogeneous. -/
theorem squareZeroRefinement_homogeneous (G : InternalGrading K V (ZMod 2))
    (L : ℕ → Submodule K V) (d : Module.End K V)
    (hd : TauCeti.LinearMap.IsHomogeneous d G.piece G.piece (1 : ZMod 2))
    (hL : ∀ n p (x : V), x ∈ L n →
      (DirectSum.decompose G.piece x p : V) ∈ L n)
    (n : ℕ) (p : ZMod 2) (x : V) (hx : x ∈ squareZeroRefinement L d n) :
    (DirectSum.decompose G.piece x p : V) ∈ squareZeroRefinement L d n := by
  unfold squareZeroRefinement at hx ⊢
  split_ifs at hx ⊢ with hn
  · exact hL _ p x hx
  · obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    have ha' : (DirectSum.decompose G.piece a p : V) ∈
        L (n / 2 + 1) ⊔ (L (n / 2) ⊓ LinearMap.ker d) :=
      (le_sup_left : L (n / 2 + 1) ≤ L (n / 2 + 1) ⊔
        (L (n / 2) ⊓ LinearMap.ker d)) (hL _ p a ha)
    have hc' : (DirectSum.decompose G.piece c p : V) ∈
        L (n / 2 + 1) ⊔ (L (n / 2) ⊓ LinearMap.ker d) :=
      (le_sup_right : L (n / 2) ⊓ LinearMap.ker d ≤ L (n / 2 + 1) ⊔
        (L (n / 2) ⊓ LinearMap.ker d)) ⟨hL _ p c hc.1, hd.isHomogeneous_ker p hc.2⟩
    simpa only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add] using
      Submodule.add_mem _ ha' hc'

/-- A finite homogeneous filtered square-zero module has an ordered homogeneous basis in which
the differential is strictly triangular. Filtration-preserving unary terms are allowed. -/
theorem exists_homogeneous_triangular_basis (G : InternalGrading K V (ZMod 2))
    (L : ℕ → Submodule K V) (hL : Antitone L) (hzero : L 0 = ⊤)
    (N : ℕ) (hN : L N = ⊥) (d : Module.End K V) (hd : d ∘ₗ d = 0)
    (hdg : TauCeti.LinearMap.IsHomogeneous d G.piece G.piece (1 : ZMod 2))
    (hpres : ∀ n x, x ∈ L n → d x ∈ L n)
    (hhom : ∀ n p (x : V), x ∈ L n →
      (DirectSum.decompose G.piece x p : V) ∈ L n) :
    ∃ (l : ℕ) (b : Basis (Fin l) K V) (s : Fin l → ZMod 2) (weight : Fin l → ℕ),
      (∀ i, b i ∈ G.piece (s i)) ∧ Monotone weight ∧
      (∀ i, 0 < weight i ∧ weight i ≤ 2 * N) ∧
      (∀ n x, x ∈ squareZeroRefinement L d n ↔
        ∀ i, weight i ≤ n → b.repr x i = 0) ∧
      ∀ i j, j ≤ i → b.repr (d (b i)) j = 0 := by
  let F := squareZeroRefinement L d
  have hFzero : F 0 = ⊤ := by
    change squareZeroRefinement L d (2 * 0) = ⊤
    rw [squareZeroRefinement_even, hzero]
  have hFN : F (2 * N) = ⊥ := by simpa [F] using hN
  obtain ⟨l, b, s, weight, hb, hw, hpos, hmem⟩ :=
    exists_ordered_homogeneous_filtration_basis G F (squareZeroRefinement_antitone L hL d)
      hFzero (2 * N) hFN (squareZeroRefinement_homogeneous G L d hdg hhom)
  exact ⟨l, b, s, weight, hb, hw, hpos, hmem,
    triangular_of_lowers_filtration b F weight hw (fun i ↦ (hpos i).1) hmem d
      (differential_lowers_squareZeroRefinement L d hd hpres)⟩

end Refinement

end JainFirst.AInfinityCategory.TwoSidedBar

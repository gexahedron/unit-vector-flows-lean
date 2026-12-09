module

public import JainFirst.Unconditional.PSS.NarySplitIsolated
public import JainFirst.Unconditional.PSS.ProductClass

/-!
# Counting isolated strips of block-split data

From the one-active-block equivalence `narySplitRigidEquiv` (package G6-T(a)):

* `finite_isolatedStrip_of_blocks`: the isolated product fibre is finite as soon as every
  isolated factor fibre is (factor finiteness transported to the product, used for G6-T(e) in the
  reverse direction as well: `finite_isolatedStrip_factor_of_product`);
* `sum_isolatedStrip_eq_sum_activeFactors`: for one endpoint pair, a one-moving-factor
  equivalence computes its weighted count using only the factor fibres at that pair;
* `sum_isolatedStrip_eq_splitCoeff`: any sum over isolated product orbits whose summand on an
  inserted orbit equals a factor summand is the split coefficient `splitCoeff` of the factor
  sums, in the block chord coordinates `blockChordEquiv`.

The summand identity on inserted orbits (`hg`) is the only input: for the literal capped weights
it is the n-ary capped-class identity and the character identity (G6-T(c), G6-T(d)).
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.PSS

open JainFirst.Floer JainFirst.Floer.SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

section Combinatorics

variable {V : Type} [Fintype V] {X : V → Type} (S : ∀ v, X v → X v → Type) (a b : ∀ v, X v)

instance [∀ v, Finite (S v (a v) (b v))] : Finite (NaryRigid S a b) := by
  unfold NaryRigid
  infer_instance

/-- Summing over one-active-block configurations. -/
theorem sum_naryRigid {R : Type} [AddCommMonoid R] [∀ v, Fintype (S v (a v) (b v))]
    [∀ v, Decidable (∀ w, w ≠ v → a w = b w)] (g : ∀ v, S v (a v) (b v) → R) :
    letI : Fintype (NaryRigid S a b) := by
      classical
      unfold NaryRigid
      infer_instance
    ∑ r : NaryRigid S a b, g r.1 r.2.2 =
      ∑ v, if ∀ w, w ≠ v → a w = b w then ∑ s, g v s else 0 := by
  classical
  simp only [NaryRigid]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_prod_type]
  split_ifs with hp
  · have : Unique (PLift (∀ w, w ≠ v → a w = b w)) := ⟨⟨⟨hp⟩⟩, fun _ ↦ rfl⟩
    rw [Fintype.sum_unique]
  · have : IsEmpty (PLift (∀ w, w ≠ v → a w = b w)) := ⟨fun h ↦ hp h.down⟩
    exact Fintype.sum_empty _

end Combinatorics

variable {V : Type} [Fintype V] [DecidableEq V] {κ : V → Type} [∀ v, Fintype (κ v)]
  {Δ : Type} [Fintype Δ] (ι : (Σ v, κ v) ≃ Δ)
  (A : ∀ v, StripData (sphereProductForm (κ v))) (P : StripData (sphereProductForm Δ))
  {c : ℝ} (hH : ∀ t x, P.hamiltonian (t, x) = c + ∑ v, (A v).hamiltonian (t, blockRestrict ι v x))
  (hJ : ∀ (t : ℝ) (x : Δ → UnitSphere) (w : TangentSpace (sphereProductModel Δ) x) (v : V)
    (i : κ v), P.complexStructure.tangentEndomorphism (t, x) w (ι ⟨v, i⟩) =
      (A v).complexStructure.tangentEndomorphism (t, blockRestrict ι v x)
        (fun j ↦ w (ι ⟨v, j⟩)) i)
  {L₀ L₁ : Set (Δ → UnitSphere)} {T₀ T₁ : ∀ v, Set (κ v → UnitSphere)}
  (hL₀ : ∀ x, x ∈ L₀ ↔ ∀ v, blockRestrict ι v x ∈ T₀ v)
  (hL₁ : ∀ x, x ∈ L₁ ↔ ∀ v, blockRestrict ι v x ∈ T₁ v)
  (hstat : ∀ w (c : HamiltonianChord (A w) (T₀ w) (T₁ w)),
    IsOpen ({chordStationaryStrip (A w) c} : Set (Strip (A w) c c)))
  {x y : HamiltonianChord P L₀ L₁}

local notation "cr" => chordRestrict ι A P hH hL₀ hL₁

include hH hJ hL₀ hL₁ hstat in
/-- Factor finiteness of isolated fibres gives product finiteness. -/
theorem finite_isolatedStrip_of_blocks
    (hfin : ∀ v (a b : HamiltonianChord (A v) (T₀ v) (T₁ v)), Finite (IsolatedStrip a b)) :
    Finite (IsolatedStrip x y) :=
  Finite.of_equiv _ (narySplitRigidEquiv ι A P hH hJ hL₀ hL₁ hstat (x := x) (y := y)).symm

include hH hJ hL₀ hL₁ hstat in
/-- Product finiteness of an isolated fibre with agreeing inactive chords gives finiteness of
the active factor fibre. -/
theorem finite_isolatedStrip_factor_of_product [Finite (IsolatedStrip x y)] (v : V)
    (h : ∀ w, w ≠ v → cr w x = cr w y) : Finite (IsolatedStrip (cr v x) (cr v y)) := by
  refine Finite.of_injective
    (fun q ↦ (narySplitRigidEquiv ι A P hH hJ hL₀ hL₁ hstat (x := x) (y := y)).symm ⟨v, ⟨h⟩, q⟩)
    fun q q' hq ↦ ?_
  have := (narySplitRigidEquiv ι A P hH hJ hL₀ hL₁ hstat (x := x) (y := y)).symm.injective hq
  exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj this).2)

include hH hJ hL₀ hL₁ hstat in
/-- **G6-T(e). Factor finiteness from product finiteness.** If every isolated product fibre is
finite (e.g. from the positive rigid finiteness of the literal category through the unary strip
realization) and every factor has a chord, every isolated factor fibre is finite. -/
theorem finite_isolatedStrip_factor_of_all
    (hne : ∀ v, Nonempty (HamiltonianChord (A v) (T₀ v) (T₁ v)))
    (hfin : ∀ x y : HamiltonianChord P L₀ L₁, Finite (IsolatedStrip x y)) (v : V)
    (a b : HamiltonianChord (A v) (T₀ v) (T₁ v)) : Finite (IsolatedStrip a b) := by
  classical
  let e := blockChordEquiv ι A P hH hL₀ hL₁
  let c : ∀ w, HamiltonianChord (A w) (T₀ w) (T₁ w) := fun w ↦ (hne w).some
  let x := e.symm (update c v a)
  let y := e.symm (update c v b)
  have hx : ∀ w, cr w x = update c v a w := fun w ↦ congrFun (e.apply_symm_apply _) w
  have hy : ∀ w, cr w y = update c v b w := fun w ↦ congrFun (e.apply_symm_apply _) w
  have h : ∀ w, w ≠ v → cr w x = cr w y := fun w hw ↦ by
    rw [hx, hy, update_of_ne hw, update_of_ne hw]
  have := hfin x y
  have hv := finite_isolatedStrip_factor_of_product ι A P hH hJ hL₀ hL₁ hstat (x := x) (y := y) v h
  rw [hx v, hy v, update_self, update_self] at hv
  exact hv

/-- The weighted count for one chosen pair of actual product chords. The factor
weights, finite fibres and insertion identity are needed only at these endpoints. -/
theorem sum_isolatedStrip_eq_sum_activeFactors {k : Type} [AddCommMonoid k]
    [∀ v, DecidableEq (HamiltonianChord (A v) (T₀ v) (T₁ v))]
    [Fintype (IsolatedStrip x y)] [∀ v, Fintype (IsolatedStrip (cr v x) (cr v y))]
    (insert : IsolatedStrip x y ≃ NaryRigid
      (fun w (a b : HamiltonianChord (A w) (T₀ w) (T₁ w)) ↦ IsolatedStrip a b)
      (fun w ↦ cr w x) (fun w ↦ cr w y))
    (g : IsolatedStrip x y → k) (gv : ∀ v, IsolatedStrip (cr v x) (cr v y) → k)
    (hg : ∀ v (h : ∀ w, w ≠ v → cr w x = cr w y) q,
      g (insert.symm ⟨v, ⟨h⟩, q⟩) = gv v q) :
    ∑ q, g q = ∑ v, if ∀ w, w ≠ v → cr w x = cr w y then ∑ q, gv v q else 0 := by
  classical
  let S := fun w (a b : HamiltonianChord (A w) (T₀ w) (T₁ w)) ↦ IsolatedStrip a b
  let : Fintype (NaryRigid S (fun w ↦ cr w x) (fun w ↦ cr w y)) := by
    unfold NaryRigid
    infer_instance
  rw [← insert.symm.sum_comp]
  exact (Finset.sum_congr rfl (fun ⟨v, ⟨h⟩, q⟩ _ ↦ hg v h q)).trans
    (sum_naryRigid S (fun w ↦ cr w x) (fun w ↦ cr w y) gv)

include hH hJ hL₀ hL₁ hstat in
/-- **Isolated product counts are split coefficients of the factor counts.** For any finite
weighted sum over the actual isolated product orbits whose summand at an inserted orbit is the
factor summand (`hg`), the total is the split coefficient of the factor totals in the block chord
coordinates. -/
theorem sum_isolatedStrip_eq_splitCoeff {k : Type} [Field k]
    [∀ v, DecidableEq (HamiltonianChord (A v) (T₀ v) (T₁ v))]
    [Fintype (IsolatedStrip x y)]
    [∀ v (a b : HamiltonianChord (A v) (T₀ v) (T₁ v)), Fintype (IsolatedStrip a b)]
    (g : IsolatedStrip x y → k)
    (gv : ∀ v (a b : HamiltonianChord (A v) (T₀ v) (T₁ v)), IsolatedStrip a b → k)
    (hg : ∀ v (h : ∀ w, w ≠ v → cr w x = cr w y) (q : IsolatedStrip (cr v x) (cr v y)),
      g ((narySplitRigidEquiv ι A P hH hJ hL₀ hL₁ hstat (x := x) (y := y)).symm
        ⟨v, ⟨h⟩, q⟩) = gv v (cr v x) (cr v y) q) :
    ∑ q, g q = splitCoeff (fun v a b ↦ ∑ q, gv v a b q)
      (blockChordEquiv ι A P hH hL₀ hL₁ x) (blockChordEquiv ι A P hH hL₀ hL₁ y) := by
  classical
  rw [sum_isolatedStrip_eq_sum_activeFactors ι A P hH hL₀ hL₁
    (narySplitRigidEquiv ι A P hH hJ hL₀ hL₁ hstat) g (fun v ↦ gv v (cr v x) (cr v y)) hg]
  unfold splitCoeff
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mul_ite, mul_one, mul_zero]
  rfl

end JainFirst.Unconditional.PSS

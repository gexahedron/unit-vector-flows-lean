module

public import JainFirst.Unconditional.PSS.NaryInactiveIsolation
public import JainFirst.Unconditional.PSS.NarySplitCount
import all JainFirst.Unconditional.PSS.NarySplitIsolated

/-! Isolated product orbits are indexed by a moving factor, compatible
inactive endpoints, the openness of those fixed inactive stationary points,
and the full isolated moving-factor fibre. Zero local sums therefore give a
zero product sum without assuming isolation of every stationary strip. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.PSS

open JainFirst.Floer JainFirst.Floer.SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] {κ : V → Type} [∀ v, Fintype (κ v)]
  {Δ : Type} [Fintype Δ] (ι : (Σ v, κ v) ≃ Δ)
  (A : ∀ v, StripData (sphereProductForm (κ v))) (P : StripData (sphereProductForm Δ))
  {c : ℝ} (hH : ∀ t x, P.hamiltonian (t, x) = c + ∑ v, (A v).hamiltonian (t, blockRestrict ι v x))
  (hJ : ∀ (t : ℝ) (x : Δ → UnitSphere) (w : TangentSpace (sphereProductModel Δ) x)
    (v : V) (i : κ v), P.complexStructure.tangentEndomorphism (t, x) w (ι ⟨v, i⟩) =
      (A v).complexStructure.tangentEndomorphism (t, blockRestrict ι v x)
        (fun j ↦ w (ι ⟨v, j⟩)) i)
  {L₀ L₁ : Set (Δ → UnitSphere)} {T₀ T₁ : ∀ v, Set (κ v → UnitSphere)}
  (hL₀ : ∀ x, x ∈ L₀ ↔ ∀ v, blockRestrict ι v x ∈ T₀ v)
  (hL₁ : ∀ x, x ∈ L₁ ↔ ∀ v, blockRestrict ι v x ∈ T₁ v)
  {x y : HamiltonianChord P L₀ L₁}

local notation "cr" => chordRestrict ι A P hH hL₀ hL₁
local notation "bS" => blockStrip ι A P hH hJ hL₀ hL₁
local notation "aS" => assembleStrip ι A P hH hJ hL₀ hL₁

/-- Actual isolated insertion requires only the openness of the fixed
inactive stationary factors at these particular endpoints. -/
def insertIsolatedOfInactive (v : V) (h : ∀ w, w ≠ v → cr w x = cr w y)
    (ho : inactiveOpen ι A P hH hL₀ hL₁ v h)
    (q : IsolatedStrip (cr v x) (cr v y)) : IsolatedStrip x y :=
  ⟨insertModuli ι A P hH hJ hL₀ hL₁ v h q.val,
    (isOpen_singleton_insertModuli_iff_inactive ι A P hH hJ hL₀ hL₁ v h q.val).2
      ⟨q.property, ho⟩⟩

/-- The two proposition factors depend only on the active index and fixed
chord endpoints, not on the isolated orbit in the active factor. -/
def NaryInactiveRigid : Type :=
  Σ v : V, Σ h : PLift (∀ w, w ≠ v → cr w x = cr w y),
    PLift (inactiveOpen ι A P hH hL₀ hL₁ v h.down) × IsolatedStrip (cr v x) (cr v y)

/-- Insert a configuration whose inactive factors are open stationary points. -/
def inactiveRigidToIsolated :
    NaryInactiveRigid ι A P hH hL₀ hL₁ (x := x) (y := y) → IsolatedStrip x y :=
  fun ⟨v, ⟨h⟩, ⟨ho⟩, q⟩ ↦ insertIsolatedOfInactive ι A P hH hJ hL₀ hL₁ v h ho q

theorem inactiveRigidToIsolated_injective :
    Injective (inactiveRigidToIsolated ι A P hH hJ hL₀ hL₁ (x := x) (y := y)) := by
  rintro ⟨v, ⟨h⟩, ⟨ho⟩, ⟨q, hq⟩⟩ ⟨v', ⟨h'⟩, ⟨ho'⟩, ⟨q', hq'⟩⟩ he
  have he' : insertModuli ι A P hH hJ hL₀ hL₁ v h q =
      insertModuli ι A P hH hJ hL₀ hL₁ v' h' q' := congrArg Subtype.val he
  by_cases hvv : v = v'
  · subst hvv
    have hqq : q = q' := insertModuli_injective ι A P hH hJ hL₀ hL₁ v h he'
    subst hqq
    rfl
  · exfalso
    induction q using Quotient.inductionOn with
    | h s =>
      induction q' using Quotient.inductionOn with
      | h s' =>
        obtain ⟨r, hr⟩ := Quotient.exact he'
        obtain ⟨a, a', t, hne⟩ := s.property
        apply hne
        have hv := fun a ↦ (assembleStrip_map_eq_iff ι A P hH hJ hL₀ hL₁ _ _ _ _).1 (hr a t) v
        have h1 := hv a
        have h2 := hv a'
        change (insertFamily ι A P hH hL₀ hL₁ v h s.val v).map _ =
          (insertFamily ι A P hH hL₀ hL₁ v' h' s'.val v).map _ at h1 h2
        rw [insertFamily_self, insertFamily_ne ι A P hH hL₀ hL₁ v' h' _ hvv,
          stationaryStripOfEq_map] at h1 h2
        exact h1.trans h2.symm

/-- Every actual isolated product orbit has precisely the inactive openness
needed by its unique active factor. -/
theorem inactiveRigidToIsolated_surjective :
    Surjective (inactiveRigidToIsolated ι A P hH hJ hL₀ hL₁ (x := x) (y := y)) := by
  classical
  rintro ⟨q, hq⟩
  induction q using Quotient.inductionOn with
  | h u =>
    obtain ⟨v, hv⟩ := (nonstationary_iff_exists_block ι A P hH hJ hL₀ hL₁ u.val).1 u.property
    have hstatw : ∀ w, w ≠ v → StationaryStrip (A w) (bS w u.val) :=
      fun w hw ↦ inactive_stationary_of_isolated ι A P hH hJ hL₀ hL₁ u v hv hq hw
    have h : ∀ w, w ≠ v → cr w x = cr w y := fun w hw ↦
      (stationaryStrip_endpoints (A w) (bS w u.val) (hstatw w hw)).symm
    have hfam : insertFamily ι A P hH hL₀ hL₁ v h (bS v u.val) = fun w ↦ bS w u.val := by
      funext w
      by_cases hw : w = v
      · subst hw
        rw [insertFamily_self]
      · rw [insertFamily_ne ι A P hH hL₀ hL₁ v h _ hw]
        exact (eq_stationaryStripOfEq (h w hw) _ (hstatw w hw)).symm
    have himg : insertModuli ι A P hH hJ hL₀ hL₁ v h
        (NativeInterface.V2.stripPoint (A v) (cr v x) (cr v y) ⟨bS v u.val, hv⟩) =
        NativeInterface.V2.stripPoint P x y u := by
      change NativeInterface.V2.stripPoint P x y
        (insertRep ι A P hH hJ hL₀ hL₁ v h ⟨bS v u.val, hv⟩) = _
      congr 1
      apply Subtype.ext
      change aS (insertFamily ι A P hH hL₀ hL₁ v h (bS v u.val)) = u.val
      rw [hfam]
      exact assembleStrip_blockStrip ι A P hH hJ hL₀ hL₁ u.val
    have hall := (isOpen_singleton_insertModuli_iff_inactive ι A P hH hJ hL₀ hL₁ v h
      (NativeInterface.V2.stripPoint (A v) (cr v x) (cr v y) ⟨bS v u.val, hv⟩)).1
        (by rwa [himg])
    exact ⟨⟨v, ⟨h⟩, ⟨hall.2⟩, ⟨_, hall.1⟩⟩, Subtype.ext himg⟩

/-- Exact native isolated-product equivalence with the inactive openness
predicate retained in the indexing type. It requires no global stationary
isolation assumption. -/
def narySplitInactiveRigidEquiv : IsolatedStrip x y ≃
    NaryInactiveRigid ι A P hH hL₀ hL₁ (x := x) (y := y) :=
  (Equiv.ofBijective (inactiveRigidToIsolated ι A P hH hJ hL₀ hL₁)
    ⟨inactiveRigidToIsolated_injective ι A P hH hJ hL₀ hL₁,
      inactiveRigidToIsolated_surjective ι A P hH hJ hL₀ hL₁⟩).symm

theorem narySplitInactiveRigidEquiv_symm_apply (v : V)
    (h : ∀ w, w ≠ v → cr w x = cr w y)
    (ho : inactiveOpen ι A P hH hL₀ hL₁ v h)
    (q : IsolatedStrip (cr v x) (cr v y)) :
    (narySplitInactiveRigidEquiv ι A P hH hJ hL₀ hL₁ (x := x) (y := y)).symm
      ⟨v, ⟨h⟩, ⟨ho⟩, q⟩ = insertIsolatedOfInactive ι A P hH hJ hL₀ hL₁ v h ho q := by
  unfold narySplitInactiveRigidEquiv
  rw [Equiv.symm_symm]
  rfl

include hH hJ hL₀ hL₁ in
/-- Finiteness of all local isolated fibres gives finiteness of the actual
product fibre, even when some stationary factor points are not isolated. -/
theorem finite_isolatedStrip_of_blocks_no_stationary
    (hfin : ∀ v (a b : HamiltonianChord (A v) (T₀ v) (T₁ v)), Finite (IsolatedStrip a b)) :
    Finite (IsolatedStrip x y) := by
  let : ∀ v, Finite (IsolatedStrip (cr v x) (cr v y)) := fun v ↦ hfin v _ _
  let : Finite (NaryInactiveRigid ι A P hH hL₀ hL₁ (x := x) (y := y)) := by
    unfold NaryInactiveRigid
    infer_instance
  exact Finite.of_equiv _ (narySplitInactiveRigidEquiv ι A P hH hJ hL₀ hL₁).symm

/-- Each active block contributes either its whole local fibre or nothing.
Consequently zero sums of the full inserted local fibres force the actual
isolated product sum to vanish, without a stationary-isolation hypothesis. -/
theorem sum_isolatedStrip_zero_of_inactive_sums {k : Type} [AddCommMonoid k]
    [Fintype (IsolatedStrip x y)] [∀ v, Fintype (IsolatedStrip (cr v x) (cr v y))]
    (g : IsolatedStrip x y → k)
    (hzero : ∀ (v : V) (h : ∀ w, w ≠ v → cr w x = cr w y)
      (ho : inactiveOpen ι A P hH hL₀ hL₁ v h),
      ∑ q, g (insertIsolatedOfInactive ι A P hH hJ hL₀ hL₁ v h ho q) = 0) :
    ∑ q, g q = 0 := by
  classical
  let : Fintype (NaryInactiveRigid ι A P hH hL₀ hL₁ (x := x) (y := y)) := by
    unfold NaryInactiveRigid
    infer_instance
  rw [← (narySplitInactiveRigidEquiv ι A P hH hJ hL₀ hL₁ (x := x) (y := y)).symm.sum_comp]
  simp only [NaryInactiveRigid, Fintype.sum_sigma, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro v _
  apply Finset.sum_eq_zero
  intro h _
  apply Finset.sum_eq_zero
  intro ho _
  rcases h with ⟨h⟩
  rcases ho with ⟨ho⟩
  change ∑ q, g (insertIsolatedOfInactive ι A P hH hJ hL₀ hL₁ v h ho q) = 0
  exact hzero v h ho

end JainFirst.Unconditional.PSS

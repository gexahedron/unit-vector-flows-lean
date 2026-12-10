module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Last hits of the original escaping half-line, and the recurrence whose
next target is the actual additive next unit of old time. -/

public noncomputable section

open Set

namespace JainFirst.Topology.ProperRay

set_option autoImplicit false

/-- The original nonnegative real half-line with its subtype topology. -/
abbrev HalfRay := Set.Ici (0 : ℝ)

@[expose] def rayZero : HalfRay := ⟨0, le_rfl⟩

@[expose] def rayStep (u : HalfRay) : HalfRay :=
  ⟨u.val + 1, add_nonneg u.property zero_le_one⟩

@[simp] theorem rayZero_val : rayZero.val = (0 : ℝ) := rfl

@[simp] theorem rayStep_val (u : HalfRay) : (rayStep u).val = u.val + 1 := rfl

variable {Y : Type*} [TopologicalSpace Y]

/-- Old time eventually leaves each literal compact set of the target. -/
@[expose] def EscapesCompacts (c : HalfRay → Y) : Prop :=
  ∀ K : Set Y, IsCompact K → ∃ T : ℝ, ∀ t : HalfRay, T ≤ t.val → c t ∉ K

variable [T2Space Y]

/-- The fibre of the value at an old time has a greatest old time. -/
theorem exists_lastHit (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) (s : HalfRay) :
    ∃ t : HalfRay, c t = c s ∧ ∀ u : HalfRay, c u = c s → u.val ≤ t.val := by
  let K : Set Y := {c s}
  let S : Set HalfRay := c ⁻¹' K
  have hK : IsCompact K := isCompact_singleton
  have hS : IsClosed S := (isClosed_singleton : IsClosed K).preimage hc
  obtain ⟨T, hT⟩ := he K hK
  have hRay : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
  have hI : IsCompact ((Subtype.val : HalfRay → ℝ) ⁻¹' Icc 0 T) :=
    hRay.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  have hSub : S ⊆ (Subtype.val : HalfRay → ℝ) ⁻¹' Icc 0 T := by
    intro u hu
    refine ⟨u.property, ?_⟩
    exact (lt_of_not_ge (fun h ↦ hT u h hu)).le
  have hCompact : IsCompact S := hI.of_isClosed_subset hS hSub
  have hS₀ : s ∈ S := by
    change c s ∈ K
    exact Set.mem_singleton _
  obtain ⟨v, hv⟩ := (hCompact.image continuous_subtype_val).exists_isGreatest
    ⟨s.val, ⟨s, hS₀, rfl⟩⟩
  obtain ⟨t, ht, htv⟩ := hv.1
  have ht' : c t = c s := Set.mem_singleton_iff.mp ht
  refine ⟨t, ht', ?_⟩
  intro u hu
  have hu' : u ∈ S := by
    change c u ∈ K
    exact Set.mem_singleton_iff.mpr hu
  exact (hv.2 ⟨u, hu', rfl⟩).trans htv.ge

/-- The last occurrence of the actual original value, not a new path value. -/
@[expose] def lastHit (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) (s : HalfRay) : HalfRay :=
  Classical.choose (exists_lastHit c hc he s)

theorem lastHit_value (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) (s : HalfRay) :
    c (lastHit c hc he s) = c s :=
  (Classical.choose_spec (exists_lastHit c hc he s)).1

theorem le_lastHit_of_eq (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) {s u : HalfRay} (h : c u = c s) :
    u.val ≤ (lastHit c hc he s).val :=
  (Classical.choose_spec (exists_lastHit c hc he s)).2 u h

/-- Start with the last visit to the original value at zero, then take the
last visit to the original value one additive unit past the previous visit. -/
@[expose] def additiveLastHits (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) : ℕ → HalfRay :=
  Nat.rec (lastHit c hc he rayZero) (fun _ u ↦ lastHit c hc he (rayStep u))

theorem additiveLastHits_zero_value (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) :
    c (additiveLastHits c hc he 0) = c rayZero :=
  lastHit_value c hc he rayZero

theorem additiveLastHits_succ_value (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) (n : ℕ) :
    c (additiveLastHits c hc he (n + 1)) =
      c (rayStep (additiveLastHits c hc he n)) :=
  lastHit_value c hc he (rayStep (additiveLastHits c hc he n))

theorem additiveLastHits_succ_lower (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) (n : ℕ) :
    (additiveLastHits c hc he n).val + 1 ≤ (additiveLastHits c hc he (n + 1)).val :=
  le_lastHit_of_eq c hc he
    (s := rayStep (additiveLastHits c hc he n))
    (u := rayStep (additiveLastHits c hc he n)) rfl

theorem le_additiveLastHits_of_eq (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) (n : ℕ) {u : HalfRay}
    (h : c u = c (additiveLastHits c hc he n)) :
    u.val ≤ (additiveLastHits c hc he n).val := by
  cases n with
  | zero =>
      exact le_lastHit_of_eq c hc he (h.trans (additiveLastHits_zero_value c hc he))
  | succ n =>
      exact le_lastHit_of_eq c hc he (h.trans (additiveLastHits_succ_value c hc he n))

theorem additiveLastHits_value_ne_succ (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) (n : ℕ) :
    c (additiveLastHits c hc he n) ≠ c (additiveLastHits c hc he (n + 1)) := by
  intro h
  have hle := le_additiveLastHits_of_eq c hc he n h.symm
  have hstep := additiveLastHits_succ_lower c hc he n
  linarith

theorem nat_le_additiveLastHits (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) (n : ℕ) :
    (n : ℝ) ≤ (additiveLastHits c hc he n).val := by
  induction n with
  | zero =>
      rw [Nat.cast_zero]
      exact Set.mem_Ici.mp (show (additiveLastHits c hc he 0).val ∈ Set.Ici (0 : ℝ)
        from (additiveLastHits c hc he 0).property)
  | succ n ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left ih 1).trans (additiveLastHits_succ_lower c hc he n)

end JainFirst.Topology.ProperRay

/-- info: 'JainFirst.Topology.ProperRay.exists_lastHit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.exists_lastHit

/-- info: 'JainFirst.Topology.ProperRay.le_additiveLastHits_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.le_additiveLastHits_of_eq

/-- info: 'JainFirst.Topology.ProperRay.additiveLastHits_succ_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.additiveLastHits_succ_lower

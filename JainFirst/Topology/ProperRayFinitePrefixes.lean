module

public import JainFirst.Topology.ProperRayArcBarrier
public import JainFirst.Topology.ProperRayLastHits
public import JainFirst.Topology.CompactPathArcs

/-! The original compact path theorem applied inside each additive old-time
window, followed by injective finite prefix pasting. No uniqueness of arcs,
classification of the target, or additional end condition is used. -/

public noncomputable section

open Function Set
open scoped unitInterval

namespace JainFirst.Topology.ProperRay

set_option autoImplicit false

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- The old additive unit window, not the generally longer interval ending
at the next last hit. -/
@[expose] def oldWindow (s : HalfRay) : Set HalfRay :=
  (Subtype.val : HalfRay → ℝ) ⁻¹' Icc s.val (s.val + 1)

@[expose] def oldTail (c : HalfRay → Y) (s : HalfRay) : Set Y :=
  c '' ((Subtype.val : HalfRay → ℝ) ⁻¹' Ioi s.val)

private def rayClamp (r : ℝ) : HalfRay := ⟨max 0 r, le_max_left 0 r⟩

private theorem rayClamp_val_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (rayClamp r).val = r := max_eq_right hr

omit [T2Space Y] in
theorem isPreconnected_oldTail {c : HalfRay → Y} (hc : Continuous c) (s : HalfRay) :
    IsPreconnected (oldTail c s) := by
  have hclamp : Continuous rayClamp :=
    (continuous_const.max continuous_id).subtype_mk (fun r ↦ le_max_left 0 r)
  have hEq : (c ∘ rayClamp) '' Ioi s.val = oldTail c s := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨rayClamp r, ?_, rfl⟩
      change s.val < (rayClamp r).val
      rwa [rayClamp_val_of_nonneg (s.property.trans (le_of_lt hr))]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u.val, hu, ?_⟩
      have hu' : rayClamp u.val = u := Subtype.ext (rayClamp_val_of_nonneg u.property)
      exact congrArg c hu'
  rw [← hEq]
  exact (isPreconnected_Ioi : IsPreconnected (Ioi s.val)).image
    (c ∘ rayClamp) (hc.comp hclamp).continuousOn

omit [T2Space Y] in
private theorem exists_oldTail_compl_of_compact {c : HalfRay → Y}
    (he : EscapesCompacts c) (s : HalfRay) {K : Set Y} (hK : IsCompact K) :
    (oldTail c s ∩ Kᶜ).Nonempty := by
  obtain ⟨T, hT⟩ := he K hK
  have hs₀ : 0 ≤ s.val := Set.mem_Ici.mp s.property
  have hu₀ : 0 ≤ max T s.val + 1 :=
    add_nonneg (hs₀.trans (le_max_right T s.val)) zero_le_one
  let u : HalfRay := ⟨max T s.val + 1, hu₀⟩
  have hsu : s.val < u.val := by dsimp [u]; linarith [le_max_right T s.val]
  have hTu : T ≤ u.val := by dsimp [u]; linarith [le_max_left T s.val]
  exact ⟨c u, ⟨u, hsu, rfl⟩, hT u hTu⟩

/-- An escaping strict old tail cannot reenter a compact injective prefix
whose two endpoint values have already had their last visits. -/
theorem oldTail_subset_prefix_compl_of_lastHits
    (hloc : LocallyReal Y) {c : HalfRay → Y} (hc : Continuous c)
    (he : EscapesCompacts c) {s t : HalfRay}
    (hst : s.val ≤ t.val)
    (hs : ∀ u : HalfRay, c u = c s → u.val ≤ s.val)
    (ht : ∀ u : HalfRay, c u = c t → u.val ≤ t.val)
    (p : Path (c s) (c t)) (hp : Injective p) :
    oldTail c t ⊆ (range p)ᶜ := by
  refine subset_arc_compl_of_avoids_endpoints hloc p hp (isPreconnected_oldTail hc t)
    ?_ ?_ (exists_oldTail_compl_of_compact he t (isCompact_range p.continuous))
  · rintro ⟨u, hu, heq⟩
    exact (not_lt_of_ge ((hs u heq).trans hst)) hu
  · rintro ⟨u, hu, heq⟩
    exact (not_lt_of_ge (ht u heq)) hu

/-- Choose each arc in the original additive unit window and end it at the
actual next last-hit value. The old times are the exact fixed recurrence. -/
theorem exists_additiveLastHit_arcs
    (hloc : LocallyReal Y) (c : HalfRay → Y) (hc : Continuous c)
    (he : EscapesCompacts c) :
    let t := additiveLastHits c hc he
    ∃ A : ∀ n : ℕ, Path (c (t n)) (c (t (n + 1))),
      (∀ n, Injective (A n)) ∧ ∀ n, range (A n) ⊆ c '' oldWindow (t n) := by
  classical
  let t := additiveLastHits c hc he
  change ∃ A : ∀ n : ℕ, Path (c (t n)) (c (t (n + 1))),
    (∀ n, Injective (A n)) ∧ ∀ n, range (A n) ⊆ c '' oldWindow (t n)
  have hOne (n : ℕ) :
      ∃ p : Path (c (t n)) (c (t (n + 1))),
        Injective p ∧ range p ⊆ c '' oldWindow (t n) := by
    let α := (t n).val
    let β := α + 1
    have hαβ : α < β := lt_add_of_pos_right α zero_lt_one
    let j : Icc α β → HalfRay := fun r ↦ ⟨r.val, (t n).property.trans r.property.1⟩
    have hj : Continuous j :=
      continuous_subtype_val.subtype_mk (fun r ↦ (t n).property.trans r.property.1)
    let f : Icc α β → Y := c ∘ j
    have hL : f ⟨α, ⟨le_rfl, hαβ.le⟩⟩ = c (t n) :=
      congrArg c (Subtype.ext rfl)
    have hR₀ : f ⟨β, ⟨hαβ.le, le_rfl⟩⟩ = c (rayStep (t n)) :=
      congrArg c (Subtype.ext rfl)
    have hR : f ⟨β, ⟨hαβ.le, le_rfl⟩⟩ = c (t (n + 1)) :=
      hR₀.trans (additiveLastHits_succ_value c hc he n).symm
    have hne : f ⟨α, ⟨le_rfl, hαβ.le⟩⟩ ≠ f ⟨β, ⟨hαβ.le, le_rfl⟩⟩ := by
      rw [hL, hR]
      exact additiveLastHits_value_ne_succ c hc he n
    obtain ⟨p, hp, hpr⟩ :=
      JainFirst.Topology.CompactPathArcs.exists_injective_path_Icc
        hαβ f (hc.comp hj) hne (fun z _ ↦ exists_realChart hloc z)
    refine ⟨p.cast hL.symm hR.symm, ?_, ?_⟩
    · simpa only [Path.cast_coe] using hp
    · intro y hy
      obtain ⟨r, hr⟩ := hpr (by simpa only [Path.cast_coe] using hy)
      exact ⟨j r, r.property, hr⟩
  choose A hi hA using hOne
  exact ⟨A, hi, hA⟩

omit [T2Space Y] in
private theorem arc_value_mem_oldTail_of_ne_zero {c : HalfRay → Y}
    {s t : HalfRay} {p : Path (c s) (c t)} (hp : Injective p)
    (hwin : range p ⊆ c '' oldWindow s) (u : unitInterval) (hu : u ≠ 0) :
    p u ∈ oldTail c s := by
  obtain ⟨r, hr, heq⟩ := hwin ⟨u, rfl⟩
  have hle : s.val ≤ r.val := hr.1
  have hne : s.val ≠ r.val := by
    intro h
    have hsr : s = r := Subtype.ext h
    have hval : p u = p 0 := heq.symm.trans ((congrArg c hsr.symm).trans p.source.symm)
    exact hu (hp hval)
  exact ⟨r, lt_of_le_of_ne hle hne, heq⟩

variable {c : HalfRay → Y} (hc : Continuous c) (he : EscapesCompacts c)

local notation "tt" => additiveLastHits c hc he
local notation "xx" => (fun n : ℕ ↦ c (tt n))

private theorem strictMono_additiveLastHits_val :
    StrictMono (fun n : ℕ ↦ (tt n).val) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact (lt_add_of_pos_right _ zero_lt_one).trans_le (additiveLastHits_succ_lower c hc he n)

private theorem oldTail_subset_any_additive_prefix_compl (hloc : LocallyReal Y)
    (n : ℕ) (p : Path (xx 0) (xx (n + 1))) (hp : Injective p) :
    oldTail c (tt (n + 1)) ⊆ (range p)ᶜ :=
  oldTail_subset_prefix_compl_of_lastHits hloc hc he
    ((strictMono_additiveLastHits_val hc he).monotone (Nat.zero_le _))
    (fun _u h ↦ le_additiveLastHits_of_eq c hc he 0 h)
    (fun _u h ↦ le_additiveLastHits_of_eq c hc he (n + 1) h) p hp

/-- All arcs in a finite prefix fit in one compact injective path, with its
original first and last endpoint. Only range containment is needed for the
later exclusion test. -/
theorem exists_injective_additive_prefix
    (hloc : LocallyReal Y)
    (A : ∀ n : ℕ, Path (xx n) (xx (n + 1)))
    (hi : ∀ n, Injective (A n))
    (hwin : ∀ n, range (A n) ⊆ c '' oldWindow (tt n))
    (n : ℕ) :
    ∃ p : Path (xx 0) (xx (n + 1)), Injective p ∧
      ∀ i, i ≤ n → range (A i) ⊆ range p := by
  induction n with
  | zero =>
      refine ⟨A 0, hi 0, ?_⟩
      intro i hi0
      have h : i = 0 := Nat.eq_zero_of_le_zero hi0
      subst i
      exact Subset.rfl
  | succ n ih =>
      obtain ⟨p, hp, hpr⟩ := ih
      have hAvoid := oldTail_subset_any_additive_prefix_compl hc he hloc n p hp
      have hJoint (u v : unitInterval) (huv : p u = A (n + 1) v) :
          u = 1 ∧ v = 0 := by
        have hv : v = 0 := by
          by_contra hv
          exact hAvoid (arc_value_mem_oldTail_of_ne_zero (hi (n + 1)) (hwin (n + 1)) v hv)
            ⟨u, huv⟩
        have hu : p u = p 1 := huv.trans ((congrArg (A (n + 1)) hv).trans
          ((A (n + 1)).source.trans p.target.symm))
        exact ⟨hp hu, hv⟩
      refine ⟨p.trans (A (n + 1)), JainFirst.Topology.CompactPathArcs.trans_injective
        hp (hi (n + 1)) hJoint, ?_⟩
      intro i hin
      rw [Path.trans_range]
      by_cases hi' : i ≤ n
      · exact (hpr i hi').trans subset_union_left
      · have h : i = n + 1 := by omega
        subst i
        exact subset_union_right

/-- Distinct arcs can meet only when adjacent, and then at their shared
endpoint. The statement uses the actual parameter of each original arc. -/
theorem additive_arcs_crossing
    (hloc : LocallyReal Y)
    (A : ∀ n : ℕ, Path (xx n) (xx (n + 1)))
    (hi : ∀ n, Injective (A n))
    (hwin : ∀ n, range (A n) ⊆ c '' oldWindow (tt n))
    {i j : ℕ} (hij : i < j) {u v : unitInterval}
    (h : A i u = A j v) :
    j = i + 1 ∧ u = 1 ∧ v = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := by
    cases j with
    | zero => omega
    | succ k => exact ⟨k, rfl⟩
  obtain ⟨p, hp, hpr⟩ := exists_injective_additive_prefix hc he hloc A hi hwin k
  have hj : v = 0 := by
    by_contra hne
    have hTail := arc_value_mem_oldTail_of_ne_zero (hi (k + 1)) (hwin (k + 1)) v hne
    have hR : A (k + 1) v ∈ range p := hpr i (by omega) ⟨u, h⟩
    exact (oldTail_subset_any_additive_prefix_compl hc he hloc k p hp) hTail hR
  have hval : A i u = xx (k + 1) :=
    h.trans ((congrArg (A (k + 1)) hj).trans (A (k + 1)).source)
  have hek : k = i := by
    by_contra hne
    have hki : i + 1 < k + 1 := by omega
    obtain ⟨q, hq, hqr⟩ := exists_injective_additive_prefix hc he hloc A hi hwin i
    have hTail : xx (k + 1) ∈ oldTail c (tt (i + 1)) :=
      ⟨tt (k + 1), strictMono_additiveLastHits_val hc he hki, rfl⟩
    have hRange : xx (k + 1) ∈ range q := hqr i le_rfl ⟨u, hval⟩
    exact (oldTail_subset_any_additive_prefix_compl hc he hloc i q hq) hTail hRange
  subst k
  exact ⟨rfl, hi i (hval.trans (A i).target.symm), hj⟩

end JainFirst.Topology.ProperRay

/-- info: 'JainFirst.Topology.ProperRay.exists_additiveLastHit_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.exists_additiveLastHit_arcs

/-- info: 'JainFirst.Topology.ProperRay.additive_arcs_crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.additive_arcs_crossing

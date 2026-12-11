module

public import JainFirst.Topology.ProperRayClosedPasting
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! Extract the original escaping curve's exact strict tails on one proper
ray. The separately chosen old-time reader need not be continuous. -/

public noncomputable section

open Filter Function Set Topology

namespace JainFirst.Topology.ProperRay

set_option autoImplicit false

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

@[expose] def rayAbove (n : ℕ) : Set HalfRay :=
  (Subtype.val : HalfRay → ℝ) ⁻¹' Ioi (n : ℝ)

@[expose] def rayAtLeast (n : ℕ) : Set HalfRay :=
  (Subtype.val : HalfRay → ℝ) ⁻¹' Ici (n : ℝ)

@[expose] def aboveRayInclusion (n : ℕ) (r : Ioi (n : ℝ)) : HalfRay :=
  ⟨r.val, (Nat.cast_nonneg n).trans r.property.le⟩

private theorem aboveRayInclusion_continuous (n : ℕ) :
    Continuous (aboveRayInclusion n) :=
  continuous_subtype_val.subtype_mk (fun r ↦ (Nat.cast_nonneg n).trans r.property.le)

private theorem aboveRayInclusion_injective (n : ℕ) : Injective (aboveRayInclusion n) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun r : HalfRay ↦ r.val) h)

omit [T2Space Y] in
/-- The open source ray keeps its original topology, both as a subset of the
real line and under the actual pasted map. -/
theorem isOpenEmbedding_aboveRay (hloc : LocallyReal Y)
    {γ : HalfRay → Y} (hγ : Continuous γ) (hi : Injective γ) (n : ℕ) :
    IsOpenEmbedding (γ ∘ aboveRayInclusion n) :=
  JainFirst.Analysis.NativeCurveLocalFullness.isOpenEmbedding_of_realCoordinates
    isOpen_Ioi (hγ.comp (aboveRayInclusion_continuous n))
    (hi.comp (aboveRayInclusion_injective n))
    (fun r ↦ exists_realChart hloc ((γ ∘ aboveRayInclusion n) r))

omit [T2Space Y] in
private theorem isOpen_image_rayAbove (hloc : LocallyReal Y)
    {γ : HalfRay → Y} (hγ : Continuous γ) (hi : Injective γ) (n : ℕ) :
    IsOpen (γ '' rayAbove n) := by
  have hr : γ '' rayAbove n = range (γ ∘ aboveRayInclusion n) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hEq : aboveRayInclusion n ⟨u.val, hu⟩ = u := Subtype.ext rfl
      exact ⟨⟨u.val, hu⟩, congrArg γ hEq⟩
    · rintro ⟨r, rfl⟩
      exact ⟨aboveRayInclusion n r, r.property, rfl⟩
  rw [hr, ← image_univ]
  exact (isOpenEmbedding_aboveRay hloc hγ hi n).isOpenMap _ isOpen_univ

omit [T2Space Y] in
/-- Both inclusions of the strict tails. The reverse inclusion is an
original-topology separation argument, not an assumption about old time. -/
theorem image_rayAbove_eq_oldTail (hloc : LocallyReal Y)
    {c γ : HalfRay → Y} (hc : Continuous c) (hγ : Continuous γ)
    (hi : Injective γ) (hclosed : IsClosedMap γ) (t : ℕ → HalfRay)
    (ht : Monotone (fun n ↦ (t n).val))
    (hlast : ∀ n : ℕ, ∀ u : HalfRay, c u = c (t n) → u.val ≤ (t n).val)
    (hnat : ∀ n, γ (rayNat n) = c (t n))
    (hslab : ∀ n, γ '' newSlab n ⊆ c '' oldWindow (t n)) (n : ℕ) :
    γ '' rayAbove n = oldTail c (t n) := by
  have hforward : γ '' rayAbove n ⊆ oldTail c (t n) := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := hy
    have hnr : (n : ℝ) < r.val := hr
    have hn : n ≤ Nat.floor r.val := Nat.le_floor hnr.le
    obtain ⟨u, hu, heq⟩ := hslab _ ⟨r, mem_newSlab_floor r, rfl⟩
    have hule : (t (Nat.floor r.val)).val ≤ u.val := hu.1
    have hnu : (t n).val ≤ u.val := (ht hn).trans hule
    have hne : (t n).val ≠ u.val := by
      intro he
      have hEq : t n = u := Subtype.ext he
      have hz : γ r = γ (rayNat n) :=
        heq.symm.trans ((congrArg c hEq.symm).trans (hnat n).symm)
      exact (ne_of_gt hnr) (congrArg Subtype.val (hi hz))
    exact ⟨u, lt_of_le_of_ne hnu hne, heq⟩
  have hOpen := isOpen_image_rayAbove hloc hγ hi n
  have hClosed : IsClosed (γ '' rayAtLeast n) :=
    hclosed (rayAtLeast n) (isClosed_Ici.preimage continuous_subtype_val)
  have hLastOut : c (t n) ∉ oldTail c (t n) := by
    rintro ⟨u, hu, heq⟩
    exact (not_lt_of_ge (hlast n u heq)) hu
  have hreverse : oldTail c (t n) ⊆ γ '' rayAbove n := by
    refine IsPreconnected.subset_left_of_subset_union hOpen hClosed.isOpen_compl
      ?_ ?_ ?_ (isPreconnected_oldTail hc (t n))
    · refine disjoint_left.mpr ?_
      rintro z ⟨r, hr, rfl⟩ hz
      have hnr : (n : ℝ) < r.val := hr
      exact hz ⟨r, hnr.le, rfl⟩
    · intro y hy
      by_cases h : y ∈ γ '' rayAtLeast n
      · left
        obtain ⟨r, hr, rfl⟩ := h
        have hnr : (n : ℝ) ≤ r.val := hr
        refine ⟨r, lt_of_le_of_ne hnr ?_, rfl⟩
        intro he
        have hEq : r = rayNat n := Subtype.ext he.symm
        exact hLastOut (by simpa only [hEq, hnat n] using hy)
      · exact Or.inr h
    · have hmem : γ (rayNat (n + 1)) ∈ γ '' rayAbove n := by
        refine ⟨rayNat (n + 1), ?_, rfl⟩
        change (n : ℝ) < ((n + 1 : ℕ) : ℝ)
        rw [Nat.cast_succ]
        exact lt_add_of_pos_right _ zero_lt_one
      exact ⟨γ (rayNat (n + 1)), hforward hmem, hmem⟩
  exact Subset.antisymm hforward hreverse

omit [TopologicalSpace Y] [T2Space Y] in
private theorem exists_pointwise_slab_reader
    {c γ : HalfRay → Y} (t : ℕ → HalfRay)
    (hnat : ∀ n, γ (rayNat n) = c (t n))
    (hslab : ∀ n, γ '' newSlab n ⊆ c '' oldWindow (t n)) :
    ∃ θ : HalfRay → HalfRay, (∀ r, γ r = c (θ r)) ∧
      (∀ r, θ r ∈ oldWindow (t (Nat.floor r.val))) ∧
      ∀ n, θ (rayNat n) = t n := by
  classical
  have hpoint (r : HalfRay) : ∃ u : HalfRay, γ r = c u ∧
      u ∈ oldWindow (t (Nat.floor r.val)) ∧
      ∀ n, r = rayNat n → u = t n := by
    by_cases hr : r.val = (Nat.floor r.val : ℝ)
    · have hEq : r = rayNat (Nat.floor r.val) := Subtype.ext hr
      refine ⟨t (Nat.floor r.val), ?_, ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩, ?_⟩
      · exact (congrArg γ hEq).trans (hnat _)
      · intro n hnr
        have hn : Nat.floor r.val = n := by rw [hnr, rayNat_val, Nat.floor_natCast]
        rw [hn]
    · obtain ⟨u, hu, heq⟩ := hslab _ ⟨r, mem_newSlab_floor r, rfl⟩
      refine ⟨u, heq.symm, hu, ?_⟩
      intro n h
      exfalso
      apply hr
      rw [h, rayNat_val, Nat.floor_natCast]
  choose θ hθ hθwin hθnat using hpoint
  exact ⟨θ, hθ, hθwin, fun n ↦ hθnat (rayNat n) n rfl⟩

private theorem reader_bounded_prefix (t : ℕ → HalfRay) (θ : HalfRay → HalfRay)
    (ht : Monotone (fun n ↦ (t n).val))
    (hw : ∀ r, θ r ∈ oldWindow (t (Nat.floor r.val))) (R : ℝ) :
    ∃ M : ℝ, ∀ r : HalfRay, r.val ≤ R → (θ r).val ≤ M := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine ⟨(t N).val + 1, ?_⟩
  intro r hr
  have hN' : Nat.floor r.val ≤ N := Nat.floor_le_of_le (hr.trans hN.le)
  have hu : (θ r).val ≤ (t (Nat.floor r.val)).val + 1 := (hw r).2
  exact hu.trans (add_le_add_left (ht hN') 1)

private theorem reader_lower_estimate (t : ℕ → HalfRay) (θ : HalfRay → HalfRay)
    (ht : ∀ n : ℕ, (n : ℝ) ≤ (t n).val)
    (hw : ∀ r, θ r ∈ oldWindow (t (Nat.floor r.val))) (r : HalfRay) :
    r.val < (θ r).val + 1 := by
  have hu : (t (Nat.floor r.val)).val ≤ (θ r).val := (hw r).1
  have hn := (ht (Nat.floor r.val)).trans hu
  linarith [Nat.lt_floor_add_one r.val]

private theorem reader_tendsto_of_lower (θ : HalfRay → HalfRay)
    (hlo : ∀ r : HalfRay, r.val < (θ r).val + 1) :
    Tendsto (fun r : HalfRay ↦ (θ r).val) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  let r₀ : HalfRay := ⟨max 0 (b + 1), le_max_left _ _⟩
  refine ⟨r₀, ?_⟩
  intro r hr
  have h₁ : r₀.val ≤ r.val := hr
  have h₂ : b + 1 ≤ r₀.val := le_max_right _ _
  linarith [hlo r]

private theorem reader_sequence_tendsto_iff (θ : HalfRay → HalfRay)
    (hlo : ∀ r : HalfRay, r.val < (θ r).val + 1)
    (hbounded : ∀ R : ℝ, ∃ M : ℝ, ∀ r : HalfRay, r.val ≤ R → (θ r).val ≤ M)
    (r : ℕ → HalfRay) :
    Tendsto (fun j ↦ (r j).val) atTop atTop ↔
      Tendsto (fun j ↦ (θ (r j)).val) atTop atTop := by
  rw [tendsto_atTop_atTop, tendsto_atTop_atTop]
  constructor
  · intro h b
    obtain ⟨N, hN⟩ := h (b + 1)
    exact ⟨N, fun j hj ↦ by linarith [hN j hj, hlo (r j)]⟩
  · intro h b
    obtain ⟨M, hM⟩ := hbounded b
    obtain ⟨N, hN⟩ := h (M + 1)
    refine ⟨N, ?_⟩
    intro j hj
    by_contra! hsmall
    have hval : (θ (r j)).val ≤ M := hM (r j) hsmall.le
    linarith [hN j hj]

/-- A single ray, its exact strict tails and its cofinal, pointwise old-time
reader, in the actual stated target topology. -/
structure ExactProperRay (c : HalfRay → Y) where
  gamma : HalfRay → Y
  times : ℕ → HalfRay
  theta : HalfRay → HalfRay
  gamma_continuous : Continuous gamma
  gamma_injective : Injective gamma
  gamma_proper : IsProperMap gamma
  gamma_positive_open : IsOpenEmbedding (gamma ∘ aboveRayInclusion 0)
  times_step : ∀ n, (times n).val + 1 ≤ (times (n + 1)).val
  strict_tails : ∀ n, gamma '' rayAbove n = oldTail c (times n)
  reader_value : ∀ r, gamma r = c (theta r)
  reader_integer : ∀ n, theta (rayNat n) = times n
  reader_slab : ∀ (n : ℕ) (r : HalfRay), (n : ℝ) < r.val → r.val < (n : ℝ) + 1 →
    theta r ∈ oldWindow (times n)
  reader_prefix_bounded : ∀ R : ℝ, ∃ M : ℝ, ∀ r : HalfRay, r.val ≤ R → (theta r).val ≤ M
  reader_tends_to_infinity : Tendsto (fun r : HalfRay ↦ (theta r).val) atTop atTop
  reader_sequence_iff : ∀ r : ℕ → HalfRay,
    Tendsto (fun j ↦ (r j).val) atTop atTop ↔
      Tendsto (fun j ↦ (theta (r j)).val) atTop atTop

/-- The original proper native ray action, with no classification, extra
properness assumption, or strengthening of the compact-path prerequisite. -/
theorem exists_exactProperRay (hloc : LocallyReal Y)
    (c : HalfRay → Y) (hc : Continuous c) (he : EscapesCompacts c) :
    Nonempty (ExactProperRay c) := by
  let t := additiveLastHits c hc he
  obtain ⟨A, hAinj, hAwin⟩ := exists_additiveLastHit_arcs hloc c hc he
  let γ := pastedRay A
  have hγ : Continuous γ := continuous_pastedRay A
  have hi : Injective γ := by
    refine injective_pastedRay A hAinj ?_
    intro i j hij u v huv
    exact additive_arcs_crossing hc he hloc A hAinj hAwin (i := i) (j := j) hij (u := u) (v := v) huv
  have hStep : ∀ n, (t n).val + 1 ≤ (t (n + 1)).val := additiveLastHits_succ_lower c hc he
  have ht : Monotone (fun n ↦ (t n).val) :=
    monotone_nat_of_le_succ (fun n ↦ (le_add_of_nonneg_right zero_le_one).trans (hStep n))
  have ht0 : ∀ n : ℕ, (n : ℝ) ≤ (t n).val := nat_le_additiveLastHits c hc he
  have hLast : ∀ n : ℕ, ∀ u : HalfRay, c u = c (t n) → u.val ≤ (t n).val :=
    fun n _ h ↦ le_additiveLastHits_of_eq c hc he n h
  have hNat : ∀ n, γ (rayNat n) = c (t n) := pastedRay_nat A
  have hSlab : ∀ n, γ '' newSlab n ⊆ c '' oldWindow (t n) := by
    intro n
    change pastedRay A '' newSlab n ⊆ c '' oldWindow (t n)
    rw [image_newSlab_pastedRay]
    exact hAwin n
  have hclosed := isClosedMap_pastedRay_of_escape hloc he hγ t ht0 hSlab
  obtain ⟨θ, hθ, hθwin, hθnat⟩ := exists_pointwise_slab_reader t hNat hSlab
  have hbound := reader_bounded_prefix t θ ht hθwin
  have hlo := reader_lower_estimate t θ ht0 hθwin
  refine ⟨{
    gamma := γ
    times := t
    theta := θ
    gamma_continuous := hγ
    gamma_injective := hi
    gamma_proper := isProperMap_of_isClosedMap_of_inj hγ hi hclosed
    gamma_positive_open := isOpenEmbedding_aboveRay hloc hγ hi 0
    times_step := hStep
    strict_tails := image_rayAbove_eq_oldTail hloc hc hγ hi hclosed t ht hLast hNat hSlab
    reader_value := hθ
    reader_integer := hθnat
    reader_slab := ?_
    reader_prefix_bounded := hbound
    reader_tends_to_infinity := reader_tendsto_of_lower θ hlo
    reader_sequence_iff := reader_sequence_tendsto_iff θ hlo hbound
  }⟩
  intro n r hlo' hhi'
  have hnn : 0 ≤ r.val := Set.mem_Ici.mp r.property
  have hf : Nat.floor r.val = n := (Nat.floor_eq_iff hnn).mpr ⟨hlo'.le, hhi'⟩
  simpa only [hf] using hθwin r

end JainFirst.Topology.ProperRay

/-- info: 'JainFirst.Topology.ProperRay.image_rayAbove_eq_oldTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.image_rayAbove_eq_oldTail

/-- info: 'JainFirst.Topology.ProperRay.exists_exactProperRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.exists_exactProperRay

module

public import JainFirst.Native.BlockF2TailCutoff
public import JainFirst.Native.BlockF2ScalarPartition

/-!
# A finite subordinate strip cover from a compact core and two tails

The two longitudinal cutoffs cover the ends. A finite family of compact
cutoffs covers the intervening rectangle and disappears on both far tails.
-/

public noncomputable section

open Function Set
open scoped BigOperators ContDiff

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "Point" => (ℝ × ℝ)

/-- The compact rectangle between the two unit-width cutoff transitions. -/
@[expose] def stripCutoffCore (R : ℝ) : Set Point :=
  Icc (-R - 2) (R + 2) ×ˢ Icc (0 : ℝ) 1

private def endSign (b : Bool) : ℝ := if b then -1 else 1

private theorem stripTailCutoff_tsupport_bound (a R : ℝ) :
    tsupport (stripTailCutoff a (R + 1)) ⊆ {z | a * z.1 ≤ -(R + 1)} := by
  refine closure_minimal ?_ (isClosed_le (continuous_const.mul continuous_fst) continuous_const)
  intro z hz
  by_contra hn
  exact hz (stripTailCutoff_eq_zero a _ z (le_of_lt (lt_of_not_ge hn)))

/-- A compact-core cover and the two open longitudinal tails give a finite
covering family with a single possible active support on each far tail. -/
theorem exists_compactCore_and_twoTail_strip_cutoffs
    {ι : Type} (R : ℝ) (hR : 0 ≤ R) (U : ι → Set Point) (hU : ∀ i, IsOpen (U i))
    (hcover : stripCutoffCore R ⊆ ⋃ i, U i) :
    ∃ (F : Finset (stripCutoffCore R)) (index : stripCutoffCore R → ι)
      (φ : (Bool ⊕ F) → Point → ℝ),
      (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      tsupport (φ (Sum.inl false)) ⊆ {z | z.1 < -R} ∧
      tsupport (φ (Sum.inl true)) ⊆ {z | R < z.1} ∧
      (∀ j : F, tsupport (φ (Sum.inr j)) ⊆ U (index j.val)) ∧
      (∀ z ∈ Floer.closedStrip, ∃ i, φ i z ≠ 0) ∧
      ∃ R' : ℝ,
        (∀ z ∈ Floer.openStrip, z.1 < -R' → ∀ i ≠ Sum.inl false, z ∉ tsupport (φ i)) ∧
        (∀ z ∈ Floer.openStrip, R' < z.1 → ∀ i ≠ Sum.inl true, z ∉ tsupport (φ i)) := by
  classical
  have hK : IsCompact (stripCutoffCore R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨F, index, χ, hχ, hKχ⟩ := exists_finite_compactCore_cutoffs hK U hU hcover
  let φ : (Bool ⊕ F) → Point → ℝ :=
    Sum.elim (fun b ↦ stripTailCutoff (endSign b) (R + 1)) (fun j ↦ χ j.val)
  have hφ (i : Bool ⊕ F) : ContDiff ℝ ∞ (φ i) := by
    cases i with
    | inl b => exact contDiff_stripTailCutoff (endSign b) (R + 1)
    | inr j => exact (hχ j.val j.property).1
  have hL : tsupport (φ (Sum.inl false)) ⊆ {z : Point | z.1 < -R} := by
    intro z hz
    have h := stripTailCutoff_tsupport_bound 1 R hz
    change 1 * z.1 ≤ -(R + 1) at h
    change z.1 < -R
    linarith
  have hRi : tsupport (φ (Sum.inl true)) ⊆ {z : Point | R < z.1} := by
    intro z hz
    have h := stripTailCutoff_tsupport_bound (-1) R hz
    change -1 * z.1 ≤ -(R + 1) at h
    change R < z.1
    linarith
  have hcover' (z : Point) (hz : z ∈ Floer.closedStrip) : ∃ i, φ i z ≠ 0 := by
    by_cases hk : z ∈ stripCutoffCore R
    · obtain ⟨x, hx, hnear⟩ := hKχ z hk
      refine ⟨Sum.inr ⟨x, hx⟩, ?_⟩
      have heq : χ x z = 1 := interior_subset hnear
      change χ x z ≠ 0
      rw [heq]
      norm_num
    · have hx : ¬(-R - 2 ≤ z.1 ∧ z.1 ≤ R + 2) := fun h ↦ hk ⟨h, hz⟩
      rcases not_and_or.mp hx with h | h
      · refine ⟨Sum.inl false, ?_⟩
        change stripTailCutoff 1 (R + 1) z ≠ 0
        rw [stripTailCutoff_eq_one 1 (R + 1) z (by linarith [lt_of_not_ge h])]
        norm_num
      · refine ⟨Sum.inl true, ?_⟩
        change stripTailCutoff (-1) (R + 1) z ≠ 0
        rw [stripTailCutoff_eq_one (-1) (R + 1) z (by linarith [lt_of_not_ge h])]
        norm_num
  have hex (j : F) := ((hχ j.val j.property).2.2.1).exists_bound_of_continuousOn
    (continuous_fst.continuousOn (s := tsupport (χ j.val)))
  choose B hB using hex
  let R' := R + 2 + ∑ j : F, max (B j) 0
  have hR' : R + 2 ≤ R' := le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ ↦ le_max_right _ _)
  have htop (j : F) (z : Point) (hz : z ∈ tsupport (φ (Sum.inr j))) : |z.1| ≤ R' := by
    have hb := hB j z hz
    rw [Real.norm_eq_abs] at hb
    refine hb.trans ((le_max_left (B j) 0).trans ?_)
    have hs := Finset.single_le_sum (f := fun j : F ↦ max (B j) 0)
      (fun j _ ↦ le_max_right (B j) 0) (Finset.mem_univ j)
    exact hs.trans (le_add_of_nonneg_left (by linarith))
  refine ⟨F, index, φ, hφ, hL, hRi, fun j ↦ (hχ j.val j.property).2.2.2, hcover',
    R', ?_, ?_⟩
  · intro z _ hz i hi hs
    cases i with
    | inl b =>
      cases b with
      | false => exact hi rfl
      | true => have h := hRi hs; change R < z.1 at h; linarith
    | inr j =>
      have hb := htop j z hs
      linarith [neg_abs_le z.1]
  · intro z _ hz i hi hs
    cases i with
    | inl b =>
      cases b with
      | false => have h := hL hs; change z.1 < -R at h; linarith
      | true => exact hi rfl
    | inr j =>
      have hb := htop j z hs
      linarith [le_abs_self z.1]

end JainFirst.Native.Slice.Block

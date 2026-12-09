module

public import JainFirst.Floer.SplitProductIndex
public import JainFirst.Floer.BrokenStrips

/-!
# The index budget of a strip building in dimensions zero and one

Nonconstant regular strip levels cost at least one, nonconstant discs cost at least two,
and spheres with Chern number at least two cost at least four. Their sum determines all
possible nonconstant components in total index one or two.

This file proves the finite integer argument. The index balance, positivity for each
actual component, and the existence of a stable limit are not asserted. In particular,
the sphere bound is an explicit premise; minimal Maslov number two alone is not used to
infer minimal Chern number two. Index two includes the unbroken index-two case.
-/

public noncomputable section

open scoped BigOperators ContDiff Manifold

namespace JainFirst.StripCompactness

private theorem sum_lower_bound {n : ℕ} {f : Fin n → ℤ} {k : ℤ}
    (h : ∀ i, k ≤ f i) : n * k ≤ ∑ i, f i := by
  calc
    _ = ∑ _i : Fin n, k := by simp
    _ ≤ ∑ i, f i := Finset.sum_le_sum fun i _ ↦ h i

/-- The number of nonconstant components is bounded by their minimum index costs. -/
theorem component_index_budget {n d s : ℕ}
    {strip : Fin n → ℤ} {disc : Fin d → ℤ} {sphere : Fin s → ℤ} {N : ℤ}
    (hstrip : ∀ i, 1 ≤ strip i) (hdisc : ∀ i, 2 ≤ disc i)
    (hsphere : ∀ i, 4 ≤ sphere i)
    (hbalance : (∑ i, strip i) + (∑ i, disc i) + (∑ i, sphere i) = N) :
    (n : ℤ) + 2 * d + 4 * s ≤ N := by
  have hl := sum_lower_bound hstrip
  have hd := sum_lower_bound hdisc
  have hs := sum_lower_bound hsphere
  linarith

private theorem index_at_le_total {n d s : ℕ}
    {strip : Fin n → ℤ} {disc : Fin d → ℤ} {sphere : Fin s → ℤ} {N : ℤ}
    (hstrip : ∀ i, 1 ≤ strip i) (hdisc : ∀ i, 2 ≤ disc i)
    (hsphere : ∀ i, 4 ≤ sphere i)
    (hbalance : (∑ i, strip i) + (∑ i, disc i) + (∑ i, sphere i) = N)
    (i : Fin n) : strip i ≤ N := by
  have hle := Finset.single_le_sum (s := Finset.univ)
    (fun j _ ↦ (hstrip j).trans' (by norm_num)) (Finset.mem_univ i)
  have hd : 0 ≤ ∑ j, disc j := Finset.sum_nonneg fun j _ ↦ by linarith [hdisc j]
  have hs : 0 ≤ ∑ j, sphere j := Finset.sum_nonneg fun j _ ↦ by linarith [hsphere j]
  linarith

/-- An index-one building has one index-one strip and no nonconstant disc or sphere
components, provided the component lower bounds and the index balance hold. -/
theorem index_one_components {n d s : ℕ}
    {strip : Fin n → ℤ} {disc : Fin d → ℤ} {sphere : Fin s → ℤ}
    (hstrip : ∀ i, 1 ≤ strip i) (hdisc : ∀ i, 2 ≤ disc i)
    (hsphere : ∀ i, 4 ≤ sphere i)
    (hbalance : (∑ i, strip i) + (∑ i, disc i) + (∑ i, sphere i) = 1) :
    n = 1 ∧ d = 0 ∧ s = 0 ∧ ∀ i, strip i = 1 := by
  have hb := component_index_budget hstrip hdisc hsphere hbalance
  have hd : d = 0 := by omega
  have hs : s = 0 := by omega
  have hn : n = 1 := by
    have hnle : n ≤ 1 := by omega
    by_contra h
    have hnzero : n = 0 := by omega
    subst n
    subst d
    subst s
    simp at hbalance
  exact ⟨hn, hd, hs, fun i ↦ le_antisymm
    (index_at_le_total hstrip hdisc hsphere hbalance i) (hstrip i)⟩

/-- The complete index-two list: an unbroken index-two strip, two index-one levels,
or no nonconstant strip levels and one Maslov-two disc. There are no spheres.
The residual strip in the last case must separately be identified as stationary. -/
theorem index_two_components {n d s : ℕ}
    {strip : Fin n → ℤ} {disc : Fin d → ℤ} {sphere : Fin s → ℤ}
    (hstrip : ∀ i, 1 ≤ strip i) (hdisc : ∀ i, 2 ≤ disc i)
    (hsphere : ∀ i, 4 ≤ sphere i)
    (hbalance : (∑ i, strip i) + (∑ i, disc i) + (∑ i, sphere i) = 2) :
    s = 0 ∧
      ((n = 1 ∧ d = 0 ∧ ∀ i, strip i = 2) ∨
        (n = 2 ∧ d = 0 ∧ ∀ i, strip i = 1) ∨
        (n = 0 ∧ d = 1 ∧ ∀ i, disc i = 2)) := by
  have hb := component_index_budget hstrip hdisc hsphere hbalance
  have hs : s = 0 := by omega
  refine ⟨hs, ?_⟩
  subst s
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hbalance
  by_cases hd : d = 0
  · subst d
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hbalance
    have hn : n = 1 ∨ n = 2 := by
      have hnle : n ≤ 2 := by omega
      have hnne : n ≠ 0 := by rintro rfl; simp at hbalance
      omega
    rcases hn with rfl | rfl
    · refine Or.inl ⟨rfl, rfl, fun i ↦ ?_⟩
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      simpa only [hi, Fin.sum_univ_one] using hbalance
    · refine Or.inr (Or.inl ⟨rfl, rfl, fun i ↦ ?_⟩)
      have heq : strip 0 + strip 1 = 2 := by simpa [Fin.sum_univ_two] using hbalance
      have h₀ := hstrip 0
      have h₁ := hstrip 1
      fin_cases i <;> dsimp <;> omega
  · have hn : n = 0 := by omega
    have hd' : d = 1 := by omega
    subst n
    subst d
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hbalance
    refine Or.inr (Or.inr ⟨rfl, rfl, fun i ↦ ?_⟩)
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    simpa only [hi, Fin.sum_univ_one] using hbalance

/-- A broken strip with no nonstationary levels has identical external chords. This is
the endpoint statement used when the only positive-index component is a disc bubble. -/
theorem endpoints_eq_of_no_levels
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {form : TauCeti.SmoothTwoForm I M} {L₀ L₁ : Set M}
    {D : Floer.StripData form} {input output : Floer.HamiltonianChord D L₀ L₁}
    (b : Floer.BrokenStrip input output) (hb : b.length = 0) : input = output := by
  have hfin : Fin.last b.length = (0 : Fin (b.length + 1)) := by
    apply Fin.ext
    simpa using hb
  exact b.input_eq.symm.trans ((congrArg b.chord hfin).trans b.output_eq)

end JainFirst.StripCompactness

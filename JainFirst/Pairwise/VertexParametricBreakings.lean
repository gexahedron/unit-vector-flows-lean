module

public import JainFirst.Pairwise.VertexContinuationEnergy

/-!
# Possible broken strips along an ordinary vertex family

The ordered chords are `(M₊, m₊, M₋, m₋)`, with mod-two degrees
`(0, 1, 1, 0)`. Parametric regularity gives nonnegative ordinary indices;
positive energy and the affine vertex energy formula then exclude all
but one type of broken boundary in the selected index-one moduli space.

The finite-chain statements apply to arbitrarily many nonstationary
components. They do not assume a two-level compactification in advance.
The analytic attachment of indices, energy, and degree parity remains
explicit in `VertexParametricStep`.
-/

@[expose] public noncomputable section

namespace JainFirst.Pairwise

/-- Mod-two degrees of the ordered vertex generators. -/
def vertexParityDegree : Fin 4 → ℤ := ![0, 1, 1, 0]

/-- The three restrictions on a nonstationary component of a regular
one-parameter ordinary strip family. -/
structure VertexParametricStep (δ : ℝ) (index : ℤ) (i j : Fin 4) : Prop where
  index_nonneg : 0 ≤ index
  energy_pos : 0 < vertexAffineEnergy δ index i j
  parity : (index + vertexParityDegree i - vertexParityDegree j) % 2 = 0

/-- At index zero, a nonstationary component runs from a minimum to the
opposite maximum. -/
theorem VertexParametricStep.zero_endpoints {δ : ℝ} (hδ : δ < Real.pi)
    {i j : Fin 4} (h : VertexParametricStep δ 0 i j) :
    (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0) := by
  have henergy := h.energy_pos
  have hparity := h.parity
  fin_cases i <;> fin_cases j <;>
    norm_num [vertexParityDegree] at hparity <;>
    norm_num [vertexAffineEnergy, vertexContinuationEnergy,
      vertexMaximumIndicator] at henergy <;> norm_num <;> linarith

/-- A maximum has no nonstationary outgoing index-zero component. -/
theorem VertexParametricStep.index_pos_of_maximum {δ : ℝ} (hδ : δ < Real.pi)
    {d : ℤ} {i j : Fin 4} (h : VertexParametricStep δ d i j)
    (hi : i = 0 ∨ i = 2) : 0 < d := by
  have hd := h.index_nonneg
  by_contra hn
  have hzero : d = 0 := by omega
  subst d
  have henergy := h.energy_pos
  rw [vertexAffineEnergy_zero] at henergy
  exact (not_lt_of_ge (vertexContinuationEnergy_maximum_nonpos hδ i j hi)) henergy

/-- A finite broken strip with its total ordinary index and number of
nonstationary components. -/
inductive VertexParametricChain (δ : ℝ) : Fin 4 → Fin 4 → ℤ → ℕ → Prop
  | nil (i : Fin 4) : VertexParametricChain δ i i 0 0
  | cons {i j k : Fin 4} {d e : ℤ} {n : ℕ}
      (step : VertexParametricStep δ d i j)
      (tail : VertexParametricChain δ j k e n) :
      VertexParametricChain δ i k (d + e) (n + 1)

/-- Every finite broken chain in a regular ordinary family has
nonnegative total ordinary index. -/
theorem VertexParametricChain.index_nonneg {δ : ℝ} {i j : Fin 4}
    {d : ℤ} {n : ℕ} (h : VertexParametricChain δ i j d n) : 0 ≤ d := by
  induction h with
  | nil => exact le_rfl
  | cons step _ ih => exact add_nonneg step.index_nonneg ih

/-- An index-zero chain is either empty or a single minimum-to-opposite-maximum
component. In particular it cannot break into further nonstationary pieces. -/
theorem VertexParametricChain.zero_classification {δ : ℝ} (hδ : δ < Real.pi)
    {i j : Fin 4} {d : ℤ} {n : ℕ} (h : VertexParametricChain δ i j d n)
    (hd : d = 0) :
    (n = 0 ∧ i = j) ∨
      (n = 1 ∧ ((i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0))) := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons i j k d e n step tail ih =>
    have hdnonneg := step.index_nonneg
    have henonneg := tail.index_nonneg
    have hd0 : d = 0 := by omega
    have he0 : e = 0 := by omega
    subst d
    have hends := step.zero_endpoints hδ
    rcases ih he0 with ⟨hn, hjk⟩ | ⟨hn, htailends⟩
    · subst n
      subst k
      exact Or.inr ⟨rfl, hends⟩
    · rcases hends with ⟨_, hj⟩ | ⟨_, hj⟩ <;>
        rcases htailends with ⟨hj', _⟩ | ⟨hj', _⟩ <;> omega

/-- Starting at a maximum, a total-index-zero chain is empty. -/
theorem VertexParametricChain.zero_from_maximum {δ : ℝ} (hδ : δ < Real.pi)
    {i j : Fin 4} {n : ℕ} (h : VertexParametricChain δ i j 0 n)
    (hi : i = 0 ∨ i = 2) : n = 0 ∧ i = j := by
  rcases h.zero_classification hδ rfl with he | ⟨_, hends⟩
  · exact he
  · rcases hi with hi | hi <;>
      rcases hends with ⟨hi', _⟩ | ⟨hi', _⟩ <;> omega

/-- Every selected index-one chain has at most two nonstationary levels. -/
theorem VertexParametricChain.selected_length {δ : ℝ} (hδ : δ < Real.pi)
    {d : ℤ} {n : ℕ} (h : VertexParametricChain δ 0 2 d n)
    (hd : d = 1) : n = 1 ∨ n = 2 := by
  cases h with
  | @cons _ j _ a b m step tail =>
    have ha := step.index_pos_of_maximum hδ (Or.inl rfl)
    have hb := tail.index_nonneg
    have hb0 : b = 0 := by omega
    rcases tail.zero_classification hδ hb0 with ⟨hm, _⟩ | ⟨hm, _⟩ <;> omega

/-- If a selected index-one chain breaks, its first component has index one
and ends at `m₊`; its entire remaining chain is one index-zero component
from `m₊` to `M₋`. This identifies the boundary type, not merely its length. -/
theorem selected_parametric_breaking {δ : ℝ} (hδ : δ < Real.pi)
    {j : Fin 4} {d e : ℤ} {n : ℕ}
    (step : VertexParametricStep δ d 0 j)
    (tail : VertexParametricChain δ j 2 e n)
    (hindex : d + e = 1) (hn : 0 < n) :
    d = 1 ∧ e = 0 ∧ j = 1 ∧ n = 1 := by
  have hd := step.index_pos_of_maximum hδ (Or.inl rfl)
  have he := tail.index_nonneg
  have hd1 : d = 1 := by omega
  have he0 : e = 0 := by omega
  refine ⟨hd1, he0, ?_⟩
  rcases tail.zero_classification hδ he0 with ⟨hn0, _⟩ | ⟨hn1, hends⟩
  · omega
  · rcases hends with ⟨hj, _⟩ | ⟨_, hbad⟩
    · exact ⟨hj, hn1⟩
    · omega

end JainFirst.Pairwise

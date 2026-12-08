module

public import JainFirst.Unconditional.ContinuationBubbles.TreeFootprintBudget
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Find

/-! A genuine affine packing uses the original strip sequence, the physical
limit curves and their original area densities. Maximality is a finite
energy consequence; an analytic extension result is still required to
deduce that no point of residual concentration is left. -/

@[expose] public noncomputable section

open BigOperators Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Ic" => 𝓘(ℝ, ℂ)

/-- A finite affine packing of actual physical bubble limits. Its area is
the symplectic area of the recorded curves, not an assigned cost function.
The analytic evidence for an individual rescaled limit can be kept by
a stronger predicate on this structure. -/
structure PhysicalAffinePacking
    (u : ℕ → ContinuationStrip D lower upper input output) (δ : ℝ) (N : ℕ) where
  subsequence : ℕ → ℕ
  strict : StrictMono subsequence
  center : Fin N → ℕ → ℂ
  scale : Fin N → ℕ → ℝ
  domain : Fin N → Set ℂ
  domain_native : ∀ i, domain i = univ ∨ domain i = boundaryHalfPlane
  attachment : Fin N → Finset ℂ
  map : Fin N → ℂ → M
  area_integrable : ∀ i, IntegrableOn (boundaryAreaDensity form (map i) (domain i)) (domain i)
  area_gap : ∀ i, δ ≤ ∫ z in domain i, boundaryAreaDensity form (map i) (domain i) z
  scale_nonzero : ∀ i, ∀ᶠ n in atTop, scale i n ≠ 0
  pair : ∀ i j, i ≠ j → BubbleChartPair center scale attachment i j
  native_test : ∀ m i, ∀ᶠ n in atTop,
    physicalBubbleFootprint (center i n) (scale i n)
      (trimmedBubbleDomain (domain i) (attachment i) m) ⊆ closedStrip
  native_test_area : ∀ m i, Tendsto (fun n ↦ ∫ q in
      physicalBubbleFootprint (center i n) (scale i n)
        (trimmedBubbleDomain (domain i) (attachment i) m),
      continuationDensity D (u (subsequence n)).map q)
    atTop (𝓝 (∫ z in trimmedBubbleDomain (domain i) (attachment i) m,
      boundaryAreaDensity form (map i) (domain i) z))

theorem PhysicalAffinePacking.card_mul_gap_le
    {u : ℕ → ContinuationStrip D lower upper input output} {δ B : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u δ N) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    (N : ℝ) * δ ≤ B := by
  have domain_closed (i : Fin N) : IsClosed (P.domain i) := by
    rcases P.domain_native i with h | h
    · exact h.symm ▸ isClosed_univ
    · exact h.symm ▸ (isClosed_le continuous_const continuous_im)
  obtain ⟨hgap,harea⟩ := native_compatible_bubble_tree_area_budget
    (fun n ↦ u (P.subsequence n)) P.center P.scale P.domain P.attachment
    domain_closed P.scale_nonzero P.pair P.native_test
    (fun i ↦ boundaryAreaDensity form (P.map i) (P.domain i)) P.area_integrable
    P.native_test_area B (P.strict.tendsto_atTop.eventually hB) P.area_gap
  simpa using hgap.trans harea

/-- Among compatible original-source configurations satisfying an additional
analytic predicate, a configuration of maximal size exists as soon as one
initial configuration exists. In particular, a genuine added descendant
cannot be omitted if it would extend the maximal configuration on a further
original subsequence. The needed analytic extension is not assumed proved. -/
theorem exists_maximal_physical_affine_packing
    {u : ℕ → ContinuationStrip D lower upper input output} {δ B : ℝ}
    (hδ : 0 < δ) (hB0 : 0 ≤ B) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    (P : ∀ N, PhysicalAffinePacking u δ N → Prop)
    {N₀ : ℕ} (X₀ : PhysicalAffinePacking u δ N₀) (h₀ : P N₀ X₀) :
    ∃ (N : ℕ) (X : PhysicalAffinePacking u δ N), P N X ∧ N₀ ≤ N ∧
      ∀ N' (X' : PhysicalAffinePacking u δ N'), P N' X' → N' ≤ N := by
  classical
  let cap := ⌊B / δ⌋₊
  let A (n : ℕ) := ∃ X : PhysicalAffinePacking u δ n, P n X
  have hcap {n : ℕ} (X : PhysicalAffinePacking u δ n) : n ≤ cap := by
    apply (Nat.le_floor_iff (div_nonneg hB0 hδ.le)).2
    exact (le_div_iff₀ hδ).2 (X.card_mul_gap_le hB)
  obtain ⟨X,hX⟩ := Nat.findGreatest_spec (P := A) (hcap X₀) ⟨X₀,h₀⟩
  exact ⟨Nat.findGreatest A cap,X,hX,Nat.le_findGreatest (hcap X₀) ⟨X₀,h₀⟩,
    fun _ Y hY ↦ Nat.le_findGreatest (hcap Y) ⟨Y,hY⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.card_mul_gap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.card_mul_gap_le

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_maximal_physical_affine_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_maximal_physical_affine_packing

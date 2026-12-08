module

public import JainFirst.Unconditional.ContinuationBubbles.FootprintSeparation
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy

/-! Simultaneous physical footprints charge their genuine area on the
original continuation sequence. The affine rescalings are never used to
redefine or add energy to the given strip. -/

@[expose] public noncomputable section

open BigOperators Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)

/-- The physically measured original source region, in real strip coordinates. -/
def physicalBubbleFootprint (c : ℂ) (r : ℝ) (A : Set ℂ) : Set R2 :=
  equivRealProdCLM '' affineFootprint c r A

theorem physicalBubbleFootprint_isCompact {A : Set ℂ} (hA : IsCompact A) (c : ℂ) (r : ℝ) :
    IsCompact (physicalBubbleFootprint c r A) :=
  (hA.image (continuous_const.add (continuous_const.mul continuous_id))).image
    equivRealProdCLM.continuous

theorem physicalBubbleFootprint_disjoint {A B : Set ℂ} {c d : ℂ} {r s : ℝ}
    (hDisj : Disjoint (affineFootprint c r A) (affineFootprint d s B)) :
    Disjoint (physicalBubbleFootprint c r A) (physicalBubbleFootprint d s B) := by
  apply Set.disjoint_left.2
  rintro q ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
  exact Set.disjoint_left.1 hDisj hz (equivRealProdCLM.injective heq ▸ hw)

/-- Any finite list of pairwise separated charts (after deleting actual
attaching points in a parent) obeys the single original energy budget.
The concentration and normalization used to choose the charts are untouched. -/
theorem sum_native_bubble_footprint_energy_le
    {ι : Type*} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output)
    (c : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (A : ι → Set ℂ)
    (hA : ∀ i, IsCompact (A i))
    (hStrip : ∀ i, ∀ᶠ n in atTop, physicalBubbleFootprint (c i n) (r i n) (A i) ⊆ closedStrip)
    (hSep : ∀ i j, i ≠ j → ∀ᶠ n in atTop,
      Disjoint (affineFootprint (c i n) (r i n) (A i))
        (affineFootprint (c j n) (r j n) (A j))) :
    ∀ᶠ n in atTop,
      (∑ i, ∫ q in physicalBubbleFootprint (c i n) (r i n) (A i),
        continuationDensity D (u n).map q) ≤ (u n).energy := by
  classical
  have hall := eventually_all.2 hStrip
  have hpair : ∀ᶠ n in atTop, Pairwise
      (Disjoint on fun i ↦ physicalBubbleFootprint (c i n) (r i n) (A i)) := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' ↦ (h' h).elim
    exact (hSep i j h).mono fun _ hn _ ↦ physicalBubbleFootprint_disjoint hn
  filter_upwards [hall,hpair] with n hs hp
  rw [← integral_iUnion_fintype
    (fun i ↦ (physicalBubbleFootprint_isCompact (hA i) (c i n) (r i n)).measurableSet)
    hp (fun i ↦ (continuationDensity_integrable_closed (u n)).mono_set (hs i))]
  exact continuation_window_energy_le (u n) (iUnion_subset hs)

/-- Passing to the area of finitely many truncated bubble domains cannot
exceed the original energy bound. This is the limiting charge used before
exhausting each chart outside its descendant attachment points. -/
theorem sum_native_bubble_footprint_limit_area_le
    {ι : Type*} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output)
    (c : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (A : ι → Set ℂ)
    (hA : ∀ i, IsCompact (A i))
    (hStrip : ∀ i, ∀ᶠ n in atTop, physicalBubbleFootprint (c i n) (r i n) (A i) ⊆ closedStrip)
    (hSep : ∀ i j, i ≠ j → ∀ᶠ n in atTop,
      Disjoint (affineFootprint (c i n) (r i n) (A i))
        (affineFootprint (c j n) (r j n) (A j)))
    (B : ℝ) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    (cost : ι → ℝ)
    (hCost : ∀ i, Tendsto (fun n ↦ ∫ q in physicalBubbleFootprint (c i n) (r i n) (A i),
      continuationDensity D (u n).map q) atTop (𝓝 (cost i))) :
    ∑ i, cost i ≤ B := by
  classical
  apply le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ ↦ hCost i))
  filter_upwards [sum_native_bubble_footprint_energy_le u c r A hA hStrip hSep,hB] with n h hn
  exact h.trans hn

/-- At each original strip the retained bubble footprints and their actual
complement partition the original energy. The residual is not postulated as a
new nonnegative number: it is the original density outside those footprints. -/
theorem sum_native_bubble_footprints_and_remainder
    {ι : Type*} [Fintype ι]
    (u : ContinuationStrip D lower upper input output)
    (c : ι → ℂ) (r : ι → ℝ) (A : ι → Set ℂ)
    (hA : ∀ i, IsCompact (A i))
    (hStrip : ∀ i, physicalBubbleFootprint (c i) (r i) (A i) ⊆ closedStrip)
    (hSep : Pairwise (Disjoint on fun i ↦ affineFootprint (c i) (r i) (A i))) :
    let W := ⋃ i, physicalBubbleFootprint (c i) (r i) (A i)
    (∑ i, ∫ q in physicalBubbleFootprint (c i) (r i) (A i), continuationDensity D u.map q) +
      (∫ q in closedStrip \ W, continuationDensity D u.map q) =
      ∫ q in closedStrip, continuationDensity D u.map q := by
  classical
  let S (i : ι) := physicalBubbleFootprint (c i) (r i) (A i)
  let W := ⋃ i, S i
  have hS (i : ι) : MeasurableSet (S i) :=
    (physicalBubbleFootprint_isCompact (hA i) (c i) (r i)).measurableSet
  have hi : Pairwise (Disjoint on S) := fun _ _ h ↦ physicalBubbleFootprint_disjoint (hSep h)
  have hW : MeasurableSet W := MeasurableSet.iUnion hS
  have hWS : W ⊆ closedStrip := iUnion_subset hStrip
  change (∑ i, ∫ q in S i, continuationDensity D u.map q) +
    (∫ q in closedStrip \ W, continuationDensity D u.map q) = _
  rw [← integral_iUnion_fintype hS hi
    (fun i ↦ (continuationDensity_integrable_closed u).mono_set (hStrip i))]
  change (∫ q in W, continuationDensity D u.map q) +
    (∫ q in closedStrip \ W, continuationDensity D u.map q) = _
  rw [add_comm, setIntegral_sdiff hW (continuationDensity_integrable_closed u) hWS, sub_add_cancel]

/-- Exhausting the genuine trimmed test regions of finitely many compatible
source charts bounds the sum of their entire physical areas. A common positive
area gap then bounds the number of nonconstant bubbles at that root. This
does not assert that an unextracted residual is empty. -/
theorem bound_native_bubble_count_of_footprint_exhaustion
    {ι : Type*} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output)
    (c : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (A : ℕ → ι → Set ℂ)
    (hA : ∀ m i, IsCompact (A m i))
    (hStrip : ∀ m i, ∀ᶠ n in atTop, physicalBubbleFootprint (c i n) (r i n) (A m i) ⊆ closedStrip)
    (hSep : ∀ m i j, i ≠ j → ∀ᶠ n in atTop,
      Disjoint (affineFootprint (c i n) (r i n) (A m i))
        (affineFootprint (c j n) (r j n) (A m j)))
    (B : ℝ) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    (localArea : ℕ → ι → ℝ) (area : ι → ℝ)
    (hLocal : ∀ m i, Tendsto (fun n ↦ ∫ q in physicalBubbleFootprint (c i n) (r i n) (A m i),
      continuationDensity D (u n).map q) atTop (𝓝 (localArea m i)))
    (hFull : ∀ i, Tendsto (fun m ↦ localArea m i) atTop (𝓝 (area i)))
    {gap : ℝ} (hgap : ∀ i, gap ≤ area i) :
    (Fintype.card ι : ℝ) * gap ≤ (∑ i, area i) ∧ (∑ i, area i) ≤ B := by
  classical
  refine ⟨?_,?_⟩
  · simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hgap i)
  · apply le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ ↦ hFull i))
    exact Eventually.of_forall fun m ↦
      sum_native_bubble_footprint_limit_area_le u c r (A m) (hA m) (hStrip m) (hSep m) B hB
        (localArea m) (hLocal m)

/-- Lower semicontinuity on each fixed compact footprint suffices; no
assumption that the full sequence energy converges is needed. -/
theorem sum_native_bubble_footprint_lower_cost_le
    {ι : Type*} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output)
    (c : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (A : ι → Set ℂ)
    (hA : ∀ i, IsCompact (A i))
    (hStrip : ∀ i, ∀ᶠ n in atTop, physicalBubbleFootprint (c i n) (r i n) (A i) ⊆ closedStrip)
    (hSep : ∀ i j, i ≠ j → ∀ᶠ n in atTop,
      Disjoint (affineFootprint (c i n) (r i n) (A i))
        (affineFootprint (c j n) (r j n) (A j)))
    (B : ℝ) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B)
    (cost : ι → ℝ)
    (hCost : ∀ i ε, 0 < ε → ∀ᶠ n in atTop,
      cost i - ε ≤ ∫ q in physicalBubbleFootprint (c i n) (r i n) (A i),
        continuationDensity D (u n).map q) :
    ∑ i, cost i ≤ B := by
  classical
  by_contra! h
  let Q : ℝ := Fintype.card ι
  let ε := ((∑ i, cost i) - B) / (2 * (Q + 1))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hε : 0 < ε := div_pos (sub_pos.2 h) (by positivity)
  have hall := eventually_all.2 (fun i ↦ hCost i ε hε)
  obtain ⟨n,⟨hn,hbudget⟩,hnb⟩ := ((hall.and
    (sum_native_bubble_footprint_energy_le u c r A hA hStrip hSep)).and hB).exists
  have hs : (∑ i, (cost i - ε)) ≤ B :=
    (Finset.sum_le_sum (fun i _ ↦ hn i)).trans (hbudget.trans hnb)
  rw [Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hmul : ε * (2 * (Q + 1)) = (∑ i, cost i) - B :=
    div_mul_cancel₀ _ (by positivity)
  change (∑ i, cost i) - Q * ε ≤ B at hs
  nlinarith [mul_nonneg hQ hε.le]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physicalBubbleFootprint_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physicalBubbleFootprint_isCompact

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physicalBubbleFootprint_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physicalBubbleFootprint_disjoint

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.sum_native_bubble_footprint_energy_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.sum_native_bubble_footprint_energy_le


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.sum_native_bubble_footprint_limit_area_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.sum_native_bubble_footprint_limit_area_le


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.sum_native_bubble_footprints_and_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.sum_native_bubble_footprints_and_remainder


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.bound_native_bubble_count_of_footprint_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.bound_native_bubble_count_of_footprint_exhaustion


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.sum_native_bubble_footprint_lower_cost_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.sum_native_bubble_footprint_lower_cost_le

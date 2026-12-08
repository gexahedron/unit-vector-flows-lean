module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckComparableGeometryBoundary

/-! Actual packed incidence after inserting a comparable intermediate
chart. The old native parent-inner relation survives literally, and
the two shorter relations use genuine attachment labels and actual
compact window charges on the same selection. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

/-- An old sibling much farther away than the intermediate width remains
distant from the inserted chart, even if their ancestor attach point
coincides. This uses actual signed chart widths and measured positions. -/
theorem comparable_neck_distant_from_separated_sibling
    {b c j : ℕ → ℂ} {d s t : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hFar : ∀ n, 0 < dist (b n) (j n)) (ht : ∀ n, t n ≠ 0)
    {A B : ℝ}
    (hMove : ∀ᶠ n in atTop, dist (c n) (b n) / d n ≤ A)
    (hWidth : ∀ᶠ n in atTop, |t n|/d n ≤ B)
    (hDepth : Tendsto (fun n ↦ d n / dist (b n) (j n)) atTop (𝓝 0))
    (hSib : Tendsto (fun n ↦ |s n| / dist (b n) (j n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist (c n) (j n) / max |s n| |t n|) atTop atTop := by
  have hMove' : Tendsto (fun n ↦ dist (c n) (b n) / dist (b n) (j n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg dist_nonneg (hFar n).le)
      ?_ (by simpa only [mul_zero] using hDepth.const_mul A)
    filter_upwards [hMove] with n hn
    calc
      _ = (dist (c n) (b n)/d n) * (d n/dist (b n) (j n)) := by field_simp [(hd n).ne',(hFar n).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (div_nonneg (hd n).le (hFar n).le)
  have hWidth' : Tendsto (fun n ↦ |t n| / dist (b n) (j n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (abs_nonneg _) (hFar n).le)
      ?_ (by simpa only [mul_zero] using hDepth.const_mul B)
    filter_upwards [hWidth] with n hn
    calc
      _ = (|t n|/d n) * (d n/dist (b n) (j n)) := by field_simp [(hd n).ne',(hFar n).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (div_nonneg (hd n).le (hFar n).le)
  exact neck_charts_distant_at_larger_scale hFar ht
    (neck_normalized_distance_tendsto_one hFar hMove' (by
      simpa only [dist_self,zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))))
    hSib hWidth'

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Insert the already produced comparable chart between two unchanged
native charts. Its attaching label for the old inner comes specifically
from that old inner's measured positive area and the new chart's strict
off-exceptional-set bound. The old transitive pair and all exact native
footprint witnesses are retained by restriction, not rebuilt. -/
theorem native_comparable_neck_paid_insertion
    {ι : Type*} (u : ℕ → ContinuationStrip D lower upper input output)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (c : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (Z : ι → Finset ℂ)
    (v : ι → ℂ → M) (S : ι → Set ℂ) (outer inner middle : ι)
    (hr : ∀ i n, r i n ≠ 0)
    (hRead : ∀ i, NativeCompactFootprintReadback u σ (c i) (r i) (v i) (S i))
    (hOld : BubbleChartPair c r Z outer inner)
    {p : ℂ} (hp : p ∈ Z outer)
    (hOldPoint : Tendsto (fun n ↦ (c inner n-c outer n)/(r outer n : ℂ)) atTop (𝓝 p))
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    {A lo hi : ℝ} (hlo : 0 < lo)
    (hOffset : ∀ᶠ n in atTop, dist (c middle n) (c inner n) / d n ≤ A)
    (hComparable : ∀ᶠ n in atTop, |r middle n|/d n ∈ Icc lo hi)
    (hInnerScale : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (hDepth : Tendsto (fun n ↦ d n/|r outer n|) atTop (𝓝 0))
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ S inner)
    {η : ℝ} (hη : 0 < η)
    (hPrice : η < ∫ z in B, JainFirst.boundaryAreaDensity form (v inner) (S inner) z)
    (hSmall : ∀ q ∉ Z middle, ∃ d' > 0, ∀ᶠ n in atTop, (∫ z in ball q d',
      affineDensityPullback (c middle n) (r middle n)
        (continuationBubbleComplexDensity (u (σ n))) z) < η) :
    ∃ (κ : ℕ → ℕ) (q : ℂ), StrictMono κ ∧ StrictMono (σ ∘ κ) ∧ q ∈ Z middle ∧
      BubbleChartPair (fun i ↦ c i ∘ κ) (fun i ↦ r i ∘ κ) Z outer middle ∧
      BubbleChartPair (fun i ↦ c i ∘ κ) (fun i ↦ r i ∘ κ) Z middle inner ∧
      BubbleChartPair (fun i ↦ c i ∘ κ) (fun i ↦ r i ∘ κ) Z outer inner ∧
      Tendsto (fun n ↦ (c inner (κ n)-c middle (κ n))/(r middle (κ n) : ℂ)) atTop (𝓝 q) ∧
      Tendsto (fun n ↦ (c middle (κ n)-c outer (κ n))/(r outer (κ n) : ℂ)) atTop (𝓝 p) ∧
      (∀ i, NativeCompactFootprintReadback u (σ ∘ κ) (c i ∘ κ) (r i ∘ κ) (v i) (S i)) ∧
      0 < η := by
  obtain ⟨κ,q,_,hκ,_,_,hP,hScale,hOP,hOScale⟩ :=
    comparable_neck_signed_insertion_refinement (hr outer) (hr middle) hd hlo
      hOldPoint hOffset hComparable hInnerScale hDepth
  have hPay := (hRead inner).eventually_complex_charge hB hBS hPrice
  have hq : q ∈ Z middle := by
    by_contra h
    obtain ⟨d',hd',hLow⟩ := hSmall q h
    have hCon := native_affine_child_attachment_is_concentration u (σ ∘ κ)
      (r := r middle ∘ κ) (s := r inner ∘ κ)
      (fun n ↦ hr middle (κ n)) hP hScale hB.isBounded (hκ.tendsto_atTop.eventually hPay) d' hd'
    obtain ⟨n,hn,hn'⟩ := ((hκ.tendsto_atTop.eventually hLow).and hCon).exists
    exact (not_lt_of_ge hn') hn
  exact ⟨κ,q,hκ,hσ.comp hκ,hq,.childRight p hp hOP hOScale,.childRight q hq hP hScale,
    hOld.refine hκ,hP,hOP,fun i ↦ (hRead i).refine hκ,hη⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.comparable_neck_distant_from_separated_sibling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.comparable_neck_distant_from_separated_sibling

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_comparable_neck_paid_insertion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_comparable_neck_paid_insertion

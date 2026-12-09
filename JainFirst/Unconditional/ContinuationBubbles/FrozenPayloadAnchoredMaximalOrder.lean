module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximal

/-! Distinct retained levels give genuine signed physical-centre
separation. A finite affine parent/child pair cannot cross levels. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

theorem NativeAffineRootAnchor.re_diff_tendsto_atTop
    {a b : ℕ → ℝ} {c d : ℕ → ℂ} {r s : ℕ → ℝ} {p q : R2}
    (hc : NativeAffineRootAnchor a c r p) (hd : NativeAffineRootAnchor b d s q)
    (hsep : Tendsto (fun n ↦ b n - a n) atTop atTop) :
    Tendsto (fun n ↦ (d n).re - (c n).re) atTop atTop := by
  have hC : Tendsto (fun n ↦ (c n).re - a n) atTop (𝓝 (LInv p).re) := by
    simpa only [Function.comp_def,Complex.sub_re,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (LInv p)).comp hc.1
  have hD : Tendsto (fun n ↦ (d n).re - b n) atTop (𝓝 (LInv q).re) := by
    simpa only [Function.comp_def,Complex.sub_re,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (LInv q)).comp hd.1
  let A := (LInv q).re - (LInv p).re
  have hR := hD.sub hC
  apply Filter.tendsto_atTop.2
  intro B
  filter_upwards [hR.eventually (Ioi_mem_nhds (show A-1 < A by linarith)),
    hsep.eventually_ge_atTop (B - (A-1))] with n hn hn'
  change A-1 < (d n).re - b n - ((c n).re - a n) at hn
  linarith

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N L : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}
  {Q : FrozenPayloadPackingTrimmed D' p lo hi K P}
  {R : FrozenPayloadTrimmedPackingRetains Q₀ Q} {level : ι → Fin L} {a : Fin L → ℕ → ℝ}

/-- On their original common subsequence, native chart centres are
strictly separated in the order of the retained physical levels. -/
theorem FrozenPayloadPackingNativeAnchors.original_physical_centres_ordered
    (h : FrozenPayloadPackingNativeAnchors level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    {i j : Fin N} (hij : level (Q.root i) < level (Q.root j)) :
    Tendsto (fun n ↦ (P.center j n).re - (P.center i n).re) atTop atTop :=
  (h.anchor i).re_diff_tendsto_atTop (h.anchor j)
    ((hOrder _ _ hij).comp R.select_strict.tendsto_atTop)

/-- A true finite affine attachment has one root at the same ordered
physical level as its parent. The result preserves the actual root tag
when that tag is determined by its level and literal point. -/
theorem FrozenPayloadPackingNativeAnchors.root_eq_of_relative
    (h : FrozenPayloadPackingNativeAnchors level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    {i j : Fin N} {q : ℂ}
    (hPoint : Tendsto (fun n ↦ (P.center j n - P.center i n) / (P.scale i n : ℂ)) atTop (𝓝 q))
    (hScale : Tendsto (fun n ↦ (P.scale j n) / (P.scale i n)) atTop (𝓝 0)) :
    Q.root i = Q.root j := by
  have hChild := (h.anchor i).child_of_relative (P.scale_nonzero i) hPoint hScale
  have hc : Tendsto (fun n ↦ (P.center j n).re - (P.center i n).re) atTop (𝓝 0) := by
    have hDiff := hChild.1.sub (h.anchor i).1
    have hDiff' : Tendsto (fun n ↦ P.center j n - P.center i n) atTop (𝓝 (0 : ℂ)) := by
      rw [sub_self] at hDiff
      apply hDiff.congr'
      exact Eventually.of_forall fun _ ↦ by simp only [sub_sub_sub_cancel_right]
    simpa only [Function.comp_def,Complex.sub_re,Complex.zero_re] using
      (Complex.continuous_re.tendsto (0 : ℂ)).comp hDiff'
  have hLevel : level (Q.root i) = level (Q.root j) := by
    by_contra hNe
    obtain hlt | hlt := lt_or_gt_of_ne hNe
    · exact (not_tendsto_nhds_of_tendsto_atTop (h.original_physical_centres_ordered hOrder hlt) 0) hc
    · exact (not_tendsto_nhds_of_tendsto_atTop (h.original_physical_centres_ordered hOrder hlt) 0)
        (by simpa only [neg_sub,neg_zero] using hc.neg)
  have ht : Tendsto (fun n ↦ P.center j n - (a (level (Q.root j)) (R.select n) : ℂ))
      atTop (𝓝 (LInv (p (Q.root i)))) := by
    rw [← hLevel]
    exact hChild.1
  exact hUnique (Prod.ext hLevel (Complex.equivRealProdCLM.symm.injective (tendsto_nhds_unique ht (h.anchor j).1)))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeAffineRootAnchor.re_diff_tendsto_atTop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeAffineRootAnchor.re_diff_tendsto_atTop

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.original_physical_centres_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.original_physical_centres_ordered

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.root_eq_of_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingNativeAnchors.root_eq_of_relative

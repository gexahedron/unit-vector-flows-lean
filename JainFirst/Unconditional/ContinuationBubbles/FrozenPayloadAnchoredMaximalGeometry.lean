module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximalResidualFenceSeeds

/-! A native affine chart over a literal selected root remains anchored
on any further original refinement, and a true finite smaller chart
over it inherits the same physical root. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

/-- The actual affine centre becomes the original root after removing
the retained level's shift. The signed scale itself vanishes. -/
def NativeAffineRootAnchor (a : ℕ → ℝ) (c : ℕ → ℂ) (r : ℕ → ℝ) (p : R2) : Prop :=
  Tendsto (fun n ↦ c n - (a n : ℂ)) atTop (𝓝 (LInv p)) ∧ Tendsto r atTop (𝓝 0)

theorem NativeAffineRootAnchor.refine {a : ℕ → ℝ} {c : ℕ → ℂ} {r : ℕ → ℝ} {p : R2}
    (h : NativeAffineRootAnchor a c r p) {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    NativeAffineRootAnchor (a ∘ τ) (c ∘ τ) (r ∘ τ) p :=
  ⟨h.1.comp hτ.tendsto_atTop, h.2.comp hτ.tendsto_atTop⟩

/-- The actual selected chart is anchored at the literal root, not
just at an arbitrary point having the same frozen structure. -/
theorem native_signed_root_anchor (edge : Option Bool)
    {a : ℕ → ℝ} {c : ℕ → ℂ} {ε : ℕ → ℝ} {p : R2}
    (hc : Tendsto c atTop (𝓝 (LInv p))) (hε : Tendsto ε atTop (𝓝 0))
    (hp : ∀ top, edge = some top → p.2 = if top then 1 else 0) :
    NativeAffineRootAnchor a (fun n ↦ compactRootPhysicalCenter edge (a n) (c n))
      (fun n ↦ compactRootSignedScale edge (ε n)) p := by
  refine ⟨?_,?_⟩
  · simpa only [compactRootPhysicalCenter,add_sub_cancel_left] using compactRootLocalAnchor_tendsto edge hc hp
  · by_cases h : edge = some true
    · simpa only [compactRootSignedScale,h,ite_true,neg_zero] using hε.neg
    · simpa only [compactRootSignedScale,h,ite_false] using hε

/-- A true finite relative centre and a smaller signed scale preserve
the original root of the old chart. No absolute-centre selection of the
child is made here. -/
theorem NativeAffineRootAnchor.child_of_relative
    {a : ℕ → ℝ} {c d : ℕ → ℂ} {r s : ℕ → ℝ} {p : R2}
    (h : NativeAffineRootAnchor a c r p) (hr : ∀ᶠ n in atTop, r n ≠ 0) {q : ℂ}
    (hPoint : Tendsto (fun n ↦ (d n - c n) / (r n : ℂ)) atTop (𝓝 q))
    (hScale : Tendsto (fun n ↦ s n / r n) atTop (𝓝 0)) :
    NativeAffineRootAnchor a d s p := by
  have hrc : Tendsto (fun n ↦ (r n : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h.2
  have hΔ : Tendsto (fun n ↦ d n - c n) atTop (𝓝 0) := by
    have ht := hPoint.mul hrc
    simp only [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hr] with n hn
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hn)]
  have hd : Tendsto (fun n ↦ d n - (a n : ℂ)) atTop (𝓝 (LInv p)) := by
    have ht := hΔ.add h.1
    simp only [zero_add] at ht
    apply ht.congr'
    exact Eventually.of_forall fun n ↦ by
      change (d n - c n) + (c n - (a n : ℂ)) = d n - (a n : ℂ)
      abel
  have hs : Tendsto s atTop (𝓝 0) := by
    have ht := hScale.mul h.2
    simp only [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hr] with n hn
    exact div_mul_cancel₀ _ hn
  exact ⟨hd,hs⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}
  {Q : FrozenPayloadPackingTrimmed D' p lo hi K P}

/-- Retaining a seed retains its exact ordered-level tag, independent
of the numbering used for the larger finite bubble packing. -/
theorem FrozenPayloadTrimmedPackingRetains.original_ordered_level
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q) {L : ℕ} (level : ι → Fin L) (i : Fin N₀) :
    level (Q.root (R.indices i)) = level (Q₀.root i) :=
  congrArg level (R.original_root i)

/-- Ordered shift separation is preserved literally on the same one
further original refinement and the same ordered level labels. -/
theorem FrozenPayloadTrimmedPackingRetains.refined_ordered_shift_separation
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q) {L : ℕ} (level : ι → Fin L)
    (a : Fin L → ℕ → ℝ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    {i j : Fin N₀} (hij : level (Q₀.root i) < level (Q₀.root j)) :
    Tendsto (fun n ↦ a (level (Q.root (R.indices j))) (R.select n) -
      a (level (Q.root (R.indices i))) (R.select n)) atTop atTop := by
  rw [R.original_ordered_level level i,R.original_ordered_level level j]
  exact (hOrder _ _ hij).comp R.select_strict.tendsto_atTop

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_signed_root_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_signed_root_anchor

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeAffineRootAnchor.child_of_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeAffineRootAnchor.child_of_relative

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.refined_ordered_shift_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadTrimmedPackingRetains.refined_ordered_shift_separation

module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinementCharge

/-! Simultaneous finite insertion of one genuinely new native chart.
Every signed physical centre, source width, attaching label, original
strip index, bubble map and compact footprint integral is retained
under one common further strict refinement. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

/-- Compatibility is symmetric with the same attaching label and
coordinate in the same parent chart. -/
theorem BubbleChartPair.symm
    {ι : Type*} {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {i j : ι}
    (h : BubbleChartPair c r Z i j) : BubbleChartPair c r Z j i := by
  rcases h with hd | ⟨q,hq,hp,hs⟩ | ⟨q,hq,hp,hs⟩
  · exact .distant (hd.congr fun n ↦ by rw [dist_comm,max_comm])
  · exact .childLeft q hq hp hs
  · exact .childRight q hq hp hs

/-- It must be shown that the new chart is not merely a comparable-scale
repetition of an already retained one. A localized neck seed outside
one chart alone does not imply this exclusion for all the other charts. -/
def NativeAffineChartNonrepetition {ι : Type*}
    (c : Option ι → ℕ → ℂ) (r : Option ι → ℕ → ℝ) : Prop :=
  ∀ (i : ι) (τ : ℕ → ℕ), StrictMono τ →
    (∀ p ratio, ratio ≠ 0 →
      Tendsto (fun n ↦ (c none (τ n)-c (some i) (τ n))/(r (some i) (τ n) : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r none (τ n)/r (some i) (τ n)) atTop (𝓝 ratio) → False) ∧
    (∀ p ratio, ratio ≠ 0 →
      Tendsto (fun n ↦ (c (some i) (τ n)-c none (τ n))/(r none (τ n) : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r (some i) (τ n)/r none (τ n)) atTop (𝓝 ratio) → False)

private theorem simultaneous_strict_refinement {ι : Type*} {s : Finset ι}
    {P : ι → (ℕ → ℕ) → Prop}
    (h : ∀ i ∈ s, ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P i (ψ ∘ ψ'))
    (hP : ∀ i ∈ s, ∀ ψ ψ' : ℕ → ℕ, StrictMono ψ' → P i ψ → P i (ψ ∘ ψ')) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i ∈ s, P i ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | insert a s _ ih =>
    obtain ⟨ψ,hψ,hs⟩ := ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
      fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    obtain ⟨ψ',hψ',ha⟩ := h a (Finset.mem_insert_self a s) ψ hψ
    exact ⟨ψ ∘ ψ',hψ.comp hψ',(Finset.forall_mem_insert _ _ _).2
      ⟨ha,fun i hi ↦ hP i (Finset.mem_insert_of_mem hi) ψ ψ' hψ' (hs i hi)⟩⟩

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Here `none` is the actual new neck chart and `some i` are the
already retained native charts. The compact tests are part of the same
original native footprint witnesses. The positive threshold must lie
below every such test mass, and each ancestor's declared exceptional
set must supply the off-set upper bound at that threshold.

`preserve` carries any exact native graph/normalization certificates
along the same strict refinement in addition to the physical footprint
witnesses, with no extra subsequence. -/
theorem native_new_neck_chart_common_finite_refinement
    {ι : Type*} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output) {σ : ℕ → ℕ}
    (hσ : StrictMono σ)
    (c : Option ι → ℕ → ℂ) (r : Option ι → ℕ → ℝ) (Z : Option ι → Finset ℂ)
    (v : Option ι → ℂ → M) (S B : Option ι → Set ℂ)
    (hr : ∀ k n, r k n ≠ 0)
    (hOld : ∀ (i j : ι), i ≠ j → BubbleChartPair c r Z (some i) (some j))
    (hNew : NativeAffineChartNonrepetition c r)
    (hRead : ∀ k, NativeCompactFootprintReadback u σ (c k) (r k) (v k) (S k))
    (hB : ∀ k, IsCompact (B k)) (hBS : ∀ k, B k ⊆ S k)
    {η : ℝ} (hη : 0 < η)
    (hPrice : ∀ k, η < ∫ z in B k, JainFirst.boundaryAreaDensity form (v k) (S k) z)
    (hSmall : ∀ k, ∀ p ∉ Z k, ∃ d > 0, ∀ᶠ n in atTop, (∫ z in ball p d,
      affineDensityPullback (c k n) (r k n) (continuationBubbleComplexDensity (u (σ n))) z) < η)
    {P : (ℕ → ℕ) → Prop} (preserve : ∀ τ : ℕ → ℕ, StrictMono τ → P τ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ i j : Option ι, i ≠ j → BubbleChartPair (fun k ↦ c k ∘ τ) (fun k ↦ r k ∘ τ) Z i j) ∧
      (∀ k, NativeCompactFootprintReadback u (σ ∘ τ) (c k ∘ τ) (r k ∘ τ) (v k) (S k)) ∧
      0 < η ∧ P τ := by
  classical
  have hPay (k : Option ι) : ∀ᶠ n in atTop, η ≤ ∫ z in affineFootprint (c k n) (r k n) (B k),
      continuationBubbleComplexDensity (u (σ n)) z :=
    (hRead k).eventually_complex_charge (hB k) (hBS k) (hPrice k)
  let Pair (i : ι) (τ : ℕ → ℕ) : Prop :=
    BubbleChartPair (fun k ↦ c k ∘ τ) (fun k ↦ r k ∘ τ) Z (some i) none
  have hStep (i : ι) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ Pair i (ψ ∘ ψ') := by
    obtain ⟨ψ',hψ',hRaw⟩ := exists_raw_native_affine_pair_subsequence
      (a := c (some i) ∘ ψ) (b := c none ∘ ψ) (r := r (some i) ∘ ψ) (s := r none ∘ ψ)
      (fun n ↦ hr (some i) (ψ n)) (fun n ↦ hr none (ψ n))
    have hT := (hψ.comp hψ').tendsto_atTop
    have hNo := hNew i (ψ ∘ ψ') (hψ.comp hψ')
    refine ⟨ψ',hψ',?_⟩
    exact raw_native_affine_pair_to_paid_chart_pair u (σ ∘ ψ ∘ ψ') hRaw
      (fun k n ↦ hr k (ψ (ψ' n))) (fun k ↦ (hB k).isBounded)
      (fun k ↦ hT.eventually (hPay k))
      (fun k p hp ↦ by
        obtain ⟨d,hd,h⟩ := hSmall k p hp
        exact ⟨d,hd,hT.eventually h⟩)
      hNo.1 hNo.2
  obtain ⟨τ,hτ,hPair⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset ι))
    (P := Pair) (fun i _ ψ hψ ↦ hStep i ψ hψ)
    (fun _ _ _ _ hτ h ↦ h.refine hτ)
  refine ⟨τ,hτ,hσ.comp hτ,?_,fun k ↦ (hRead k).refine hτ,hη,preserve τ hτ⟩
  intro i j hij
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some j => exact (hPair j (Finset.mem_univ j)).symm
  | some i =>
    cases j with
    | none => exact hPair i (Finset.mem_univ i)
    | some j => exact (hOld i j (fun h ↦ hij (congrArg Option.some h))).refine hτ

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.BubbleChartPair.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.BubbleChartPair.symm

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_new_neck_chart_common_finite_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_new_neck_chart_common_finite_refinement

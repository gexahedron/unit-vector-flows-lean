module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensPacking

/-! A positive comparable annular limit has a genuine compact test off
the finite intrusive prior chart points. A further strict diagonal
makes the old trims grow while that whole test stays in the physical
residual, so actual native charge, not just total annular mass, survives. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- The physical region already tested by a finite family of old native
charts at a fixed trim. -/
def oldNativeTrimUnion {ι : Type*}
    (a : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (S : ι → Set ℂ) (Z : ι → Finset ℂ)
    (n m : ℕ) : Set (ℝ × ℝ) :=
  ⋃ i, physicalBubbleFootprint (a i n) (r i n) (trimmedBubbleDomain (S i) (Z i) m)

/-- Native residual defined by actual represented compact windows,
with no unspecified residual placeholder. -/
def oldNativeTrimResidual {ι : Type*}
    (a : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (S : ι → Set ℂ) (Z : ι → Finset ℂ)
    (n m : ℕ) : Set (ℝ × ℝ) :=
  closedStrip \ oldNativeTrimUnion a r S Z n m

/-- A genuine positive comparable-scale native limit yields an actually
charged compact test in the residual of growing old trims. Near actual
intrusive old charts and candidate punctures the test is deliberately
trimmed; their finite preimages cost no limiting area. The native
readback is used only on compact tests away from actual candidate
punctures. -/
theorem native_comparable_annular_compact_charge_in_growing_residual
    {ι : Type*} (u : ℕ → ContinuationStrip D lower upper input output)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (a : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (S : ι → Set ℂ) (Z : ι → Finset ℂ)
    (inner : ι) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (intrusions : Finset ℂ)
    (hLens : ∀ B : Set ℂ, IsCompact B → Disjoint B (intrusions : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (a inner n) (d n) B)
        (oldNativeTrimUnion a r S Z n m))
    {c : ℕ → ℂ} {s : ℕ → ℝ} {offset : ℂ} {ratio : ℝ} (hRatio : ratio ≠ 0)
    (hOffset : Tendsto (fun n ↦ (c n-a inner n)/(d n : ℂ)) atTop (𝓝 offset))
    (hRatioLim : Tendsto (fun n ↦ s n/d n) atTop (𝓝 ratio))
    {v : ℂ → M} {T : Set ℂ} (hT : IsClosed T) (punctures : Finset ℂ)
    (hRead : ∀ B : Set ℂ, IsCompact B → B ⊆ T \ (punctures : Set ℂ) →
      (∀ᶠ n in atTop, physicalBubbleFootprint (c n) (s n) B ⊆ closedStrip) ∧
      Tendsto (fun n ↦ ∫ z in physicalBubbleFootprint (c n) (s n) B,
        continuationDensity D (u (σ n)).map z) atTop
        (𝓝 (∫ z in B, JainFirst.boundaryAreaDensity form v T z)))
    (hArea : IntegrableOn (JainFirst.boundaryAreaDensity form v T) T)
    {η : ℝ} (hη : 0 < η)
    (hPositive : η < ∫ z in T, JainFirst.boundaryAreaDensity form v T z) :
    ∃ (B : Set ℂ) (κ : ℕ → ℕ), IsCompact B ∧ B ⊆ T \ (punctures : Set ℂ) ∧
      StrictMono κ ∧ StrictMono (σ ∘ κ) ∧
      (∀ n, Disjoint (physicalBubbleFootprint (c (κ n)) (s (κ n)) B)
        (oldNativeTrimUnion a r S Z (κ n) n)) ∧
      (∀ᶠ n in atTop, η ≤ ∫ z in
        physicalBubbleFootprint (c (κ n)) (s (κ n)) B ∩ oldNativeTrimResidual a r S Z (κ n) n,
        continuationDensity D (u (σ (κ n))).map z) ∧
      0 < η ∧ (η < ∫ z in B, JainFirst.boundaryAreaDensity form v T z) := by
  classical
  let P := punctures ∪ intrusions.image (fun p ↦ (p-offset)/(ratio : ℂ))
  obtain ⟨m,hm⟩ := ((tendsto_integral_trimmedBubbleDomain hT P hArea).eventually
    (lt_mem_nhds hPositive)).exists
  let B := trimmedBubbleDomain T P m
  have hB : IsCompact B := trimmedBubbleDomain_isCompact hT P m
  have hBS : B ⊆ T \ (punctures : Set ℂ) := by
    intro z hz
    refine ⟨hz.1.1,fun hpuncture ↦ hz.2 ?_⟩
    exact self_subset_thickening (by positivity) _
      (show z ∈ P from Finset.mem_union_left _ hpuncture)
  have hMap : MapsTo (planeRescale offset ratio) B (intrusions : Set ℂ)ᶜ := by
    intro z hz hZ
    have he : (planeRescale offset ratio z-offset)/(ratio : ℂ) = z := by
      simpa only [descendantCentre,Complex.ofReal_zero,zero_add] using
        descendant_centre_readback 0 offset z hRatio
    have hzP : z ∈ P := Finset.mem_union_right _
      (Finset.mem_image.2 ⟨planeRescale offset ratio z,hZ,he⟩)
    exact hz.2 (self_subset_thickening (by positivity) _ hzP)
  obtain ⟨A,hA,hAGood,hMaps⟩ :=
    comparable_affine_compact_test_in_old_regular_window hOffset hRatioLim hB
      intrusions.finite_toSet.isClosed.isOpen_compl hMap
  have hDis : Disjoint A (intrusions : Set ℂ) := Set.disjoint_left.2 fun _ hx hxF ↦ hAGood hx hxF
  have hIn : ∀ᶠ n in atTop, physicalBubbleFootprint (c n) (s n) B ⊆
      physicalBubbleFootprint (a inner n) (d n) A := by
    filter_upwards [hMaps] with n hn
    apply Set.image_mono
    rw [affineFootprint_nested_readback (a := a inner n) (b := c n) (r := d n) (s := s n) (hd n).ne']
    apply Set.image_mono
    rintro _ ⟨z,hz,rfl⟩
    simpa only [planeRescale,Complex.real_smul] using hn hz
  have hSep (m : ℕ) : ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (c n) (s n) B)
      (oldNativeTrimUnion a r S Z n m) := by
    filter_upwards [hIn,hLens A hA hDis m] with n hi hL
    exact hL.mono_left hi
  obtain ⟨κ,hκ,hκSep⟩ := extraction_forall_of_eventually hSep
  obtain ⟨hStrip,hMass⟩ := hRead B hB hBS
  have hTκ := hκ.tendsto_atTop
  refine ⟨B,κ,hB,hBS,hκ,hσ.comp hκ,hκSep,?_,hη,hm⟩
  filter_upwards [hTκ.eventually hStrip,hTκ.eventually (hMass.eventually (lt_mem_nhds hm))]
    with n hn hM
  have hSub : physicalBubbleFootprint (c (κ n)) (s (κ n)) B ⊆
      oldNativeTrimResidual a r S Z (κ n) n := fun z hz ↦
    ⟨hn hz,Set.disjoint_left.1 (hκSep n) hz⟩
  simpa only [inter_eq_left.mpr hSub] using hM.le

/-- One-call form: classify all old charts from the exact adjacent
scale placement and produce a compact positive candidate test in the
complement of the growing represented trims. Both refinements retain
the same original sequence and the actual signed affine parameters. -/
theorem native_adjacent_comparable_chart_has_growing_residual_charge
    {ι : Type*} [Fintype ι] (u : ℕ → ContinuationStrip D lower upper input output)
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (a : ι → ℕ → ℂ) (r : ι → ℕ → ℝ) (S : ι → Set ℂ) (Z : ι → Finset ℂ)
    (inner : ι) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hr : ∀ j n, r j n ≠ 0)
    (hS : ∀ j, IsClosed (S j))
    (hInner : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (hPairs : ∀ j, inner ≠ j → BubbleChartPair a r Z inner j)
    (hAdjacent : ∀ j p, p ∈ Z j →
      Tendsto (fun n ↦ (a inner n-a j n)/(r j n : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0))
    {c : ℕ → ℂ} {s : ℕ → ℝ} {offset : ℂ} {ratio : ℝ} (hRatio : ratio ≠ 0)
    (hOffset : Tendsto (fun n ↦ (c n-a inner n)/(d n : ℂ)) atTop (𝓝 offset))
    (hRatioLim : Tendsto (fun n ↦ s n/d n) atTop (𝓝 ratio))
    {v : ℂ → M} {T : Set ℂ} (hT : IsClosed T) (punctures : Finset ℂ)
    (hRead : ∀ B : Set ℂ, IsCompact B → B ⊆ T \ (punctures : Set ℂ) →
      (∀ᶠ n in atTop, physicalBubbleFootprint (c n) (s n) B ⊆ closedStrip) ∧
      Tendsto (fun n ↦ ∫ z in physicalBubbleFootprint (c n) (s n) B,
        continuationDensity D (u (σ n)).map z) atTop
        (𝓝 (∫ z in B, JainFirst.boundaryAreaDensity form v T z)))
    (hArea : IntegrableOn (JainFirst.boundaryAreaDensity form v T) T)
    {η : ℝ} (hη : 0 < η)
    (hPositive : η < ∫ z in T, JainFirst.boundaryAreaDensity form v T z) :
    ∃ (B : Set ℂ) (ρ : ℕ → ℕ), IsCompact B ∧ B ⊆ T \ (punctures : Set ℂ) ∧
      StrictMono ρ ∧ StrictMono (σ ∘ ρ) ∧
      (∀ n, Disjoint (physicalBubbleFootprint (c (ρ n)) (s (ρ n)) B)
        (oldNativeTrimUnion a r S Z (ρ n) n)) ∧
      (∀ᶠ n in atTop, η ≤ ∫ z in
        physicalBubbleFootprint (c (ρ n)) (s (ρ n)) B ∩ oldNativeTrimResidual a r S Z (ρ n) n,
        continuationDensity D (u (σ (ρ n))).map z) ∧
      0 < η ∧ (η < ∫ z in B, JainFirst.boundaryAreaDensity form v T z) := by
  obtain ⟨τ,_,F,hτ,_,_,hLens⟩ :=
    intermediate_lens_common_old_trim_avoidance a r S Z inner hd hr hS hInner hPairs hAdjacent
  have hτT := hτ.tendsto_atTop
  obtain ⟨B,κ,hB,hBP,hκ,hστκ,hSep,hMass,hη',hBPos⟩ :=
    native_comparable_annular_compact_charge_in_growing_residual u (hσ.comp hτ)
      (fun i ↦ a i ∘ τ) (fun i ↦ r i ∘ τ) S Z inner (fun n ↦ hd (τ n)) F hLens
      (c := c ∘ τ) (s := s ∘ τ) hRatio (hOffset.comp hτT) (hRatioLim.comp hτT)
      hT punctures (fun B hB hBP ↦
        let ⟨hClosed,hMass⟩ := hRead B hB hBP
        ⟨hτT.eventually hClosed,hMass.comp hτT⟩) hArea hη hPositive
  exact ⟨B,τ ∘ κ,hB,hBP,hτ.comp hκ,hστκ,hSep,hMass,hη',hBPos⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_comparable_annular_compact_charge_in_growing_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_comparable_annular_compact_charge_in_growing_residual

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_adjacent_comparable_chart_has_growing_residual_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_adjacent_comparable_chart_has_growing_residual_charge

module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinementGeometry
public import JainFirst.Unconditional.ContinuationBubbles.RescalingFootprintMassBranches
import all JainFirst.StripBubble2Separation

/-! Positive mass in one unchanged compact native child window forces
its finite parent coordinate to belong to the parent's declared finite
exceptional set, whenever that set has the specified off-set bound. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction
  ContinuationCentralEquationPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Any strict fraction of the measured compact test area is an eventual
charge for that actual signed native footprint. -/
theorem NativeCompactFootprintReadback.eventually_complex_charge
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
    {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S : Set ℂ}
    (h : NativeCompactFootprintReadback u σ c r v S)
    {A : Set ℂ} (hA : IsCompact A) (hAS : A ⊆ S) {η : ℝ}
    (hη : η < ∫ z in A, JainFirst.boundaryAreaDensity form v S z) :
    ∀ᶠ n in atTop, η ≤ ∫ z in affineFootprint (c n) (r n) A,
      continuationBubbleComplexDensity (u (σ n)) z := by
  obtain ⟨hS,hMass⟩ := h A hA hAS
  filter_upwards [hS,hMass.eventually (lt_mem_nhds hη)] with n hn hmass
  let Q := physicalBubbleFootprint (c n) (r n) A
  have hPre : equivRealProdCLM ⁻¹' Q = affineFootprint (c n) (r n) A :=
    Set.preimage_image_eq _ equivRealProdCLM.injective
  have hNull : Q ∩ openStrip =ᵐ[volume] Q :=
    (closedStrip_ae_le_openStrip hn).mono fun q hq ↦ and_iff_left_of_imp hq
  have hEq := continuationBubbleComplexDensity_integral (u (σ n)) Q
  rw [hPre,setIntegral_congr_set hNull] at hEq
  exact hmass.le.trans_eq hEq.symm

/-- A bounded original child test paying positive native mass enforces
mass in every fixed parent-neighborhood of its finite attachment. -/
theorem native_affine_child_attachment_is_concentration
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    {a b : ℕ → ℂ} {r s : ℕ → ℝ} (hr : ∀ n, r n ≠ 0) {p : ℂ}
    (hPoint : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hScale : Tendsto (fun n ↦ s n/r n) atTop (𝓝 0))
    {B : Set ℂ} (hB : Bornology.IsBounded B) {η : ℝ}
    (hPay : ∀ᶠ n in atTop, η ≤ ∫ z in affineFootprint (b n) (s n) B,
      continuationBubbleComplexDensity (u (σ n)) z) :
    ∀ d > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball p d,
      affineDensityPullback (a n) (r n) (continuationBubbleComplexDensity (u (σ n))) z := by
  intro d hd
  filter_upwards [affineFootprint_child_subset_eventually hB hPoint hScale hd,hPay]
    with n hsub hn
  let f := continuationBubbleComplexDensity (u (σ n))
  have hSource : affineFootprint (b n) (s n) B ⊆ affineFootprint (a n) (r n) (ball p d) := by
    rw [affineFootprint_nested_readback (a := a n) (b := b n) (r := r n) (s := s n) (hr n)]
    exact Set.image_mono hsub
  have hLe : (∫ z in affineFootprint (b n) (s n) B, f z) ≤
      ∫ z in affineFootprint (a n) (r n) (ball p d), f z :=
    setIntegral_mono_set (continuationBubbleComplexDensity_integrable (u (σ n))).integrableOn
      (Eventually.of_forall fun z ↦ continuationBubbleComplexDensity_nonneg (u (σ n)) z)
      hSource.eventuallySubset
  have hEq : (∫ z in affineFootprint (a n) (r n) (ball p d), f z) =
      ∫ z in ball p d, affineDensityPullback (a n) (r n) f z := by
    simpa only [affineFootprint,StripCompactness.affineFootprint,
      affineDensityPullback,planeRescale,Complex.real_smul] using
      StripCompactness.integral_affineFootprint (K := ball p d) isOpen_ball.measurableSet
        (a n) (hr n) f
  exact hn.trans (hLe.trans_eq hEq)

/-- Upgrade raw affine geometry to the genuine native packing relation.
The <η off-set comparison is used only in the finite attaching
alternatives; the actual compact mass is retained on the same indices.
The analytic exclusion of a nonzero comparable-scale repeat is explicit. -/
theorem raw_native_affine_pair_to_paid_chart_pair
    {ι : Type*} (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {i j : ι}
    (hRaw : RawNativeAffinePair (c i) (c j) (r i) (r j))
    (hScale : ∀ k n, r k n ≠ 0) {B : ι → Set ℂ} (hB : ∀ k, Bornology.IsBounded (B k))
    {η : ℝ}
    (hPay : ∀ k, ∀ᶠ n in atTop, η ≤ ∫ z in affineFootprint (c k n) (r k n) (B k),
      continuationBubbleComplexDensity (u (σ n)) z)
    (hSmall : ∀ k, ∀ p ∉ Z k, ∃ d > 0, ∀ᶠ n in atTop, (∫ z in ball p d,
      affineDensityPullback (c k n) (r k n) (continuationBubbleComplexDensity (u (σ n))) z) < η)
    (hRight : ∀ p ratio, ratio ≠ 0 →
      Tendsto (fun n ↦ (c j n - c i n) / (r i n : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r j n/r i n) atTop (𝓝 ratio) → False)
    (hLeft : ∀ p ratio, ratio ≠ 0 →
      Tendsto (fun n ↦ (c i n - c j n) / (r j n : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r i n/r j n) atTop (𝓝 ratio) → False) :
    BubbleChartPair c r Z i j := by
  rcases hRaw with hd | ⟨p,ratio,hp,hR⟩ | ⟨p,ratio,hp,hR⟩
  · exact .distant hd
  · by_cases hZero : ratio = 0
    · subst ratio
      refine .childRight p ?_ hp hR
      by_contra h
      obtain ⟨d,hd,hLow⟩ := hSmall i p h
      obtain ⟨n,hn,hn'⟩ := (hLow.and
        (native_affine_child_attachment_is_concentration u σ (hScale i) hp hR (hB j) (hPay j) d hd)).exists
      exact (not_lt_of_ge hn') hn
    · exact (hRight p ratio hZero hp hR).elim
  · by_cases hZero : ratio = 0
    · subst ratio
      refine .childLeft p ?_ hp hR
      by_contra h
      obtain ⟨d,hd,hLow⟩ := hSmall j p h
      obtain ⟨n,hn,hn'⟩ := (hLow.and
        (native_affine_child_attachment_is_concentration u σ (hScale j) hp hR (hB i) (hPay i) d hd)).exists
      exact (not_lt_of_ge hn') hn
    · exact (hLeft p ratio hZero hp hR).elim

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeCompactFootprintReadback.eventually_complex_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeCompactFootprintReadback.eventually_complex_charge

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_affine_child_attachment_is_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_affine_child_attachment_is_concentration

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.raw_native_affine_pair_to_paid_chart_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.raw_native_affine_pair_to_paid_chart_pair

module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatGrowingMaximal

/-! A true smaller-scale chart with finite lens position off the
classified old intrusions is a new original terminal chart. A smaller
chart at a prior intrusion is not declared new by this theorem. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ : ℝ} {N₀ N : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

/-- A true smaller terminal chart can pay on a compact trim away
from its own exceptional set, entirely inside the old physical
residual. The finite set F records old smaller chart positions
through the preceding common lens classification. -/
theorem native_smaller_annular_compact_charge_in_growing_residual
    {J : Type*} {σ : ℕ → ℕ}
    (a : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (F : Finset ℂ)
    (hLens : ∀ B : Set ℂ, IsCompact B → Disjoint B (F : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (a inner n) (d n) B)
        (oldNativeTrimUnion a r S Z n m))
    {c : ℕ → ℂ} {s : ℕ → ℝ} {offset : ℂ} (hGood : offset ∉ F)
    (hOffset : Tendsto (fun n ↦ (c n-a inner n)/(d n : ℂ)) atTop (𝓝 offset))
    (hSmall : Tendsto (fun n ↦ s n/d n) atTop (𝓝 0))
    {v : ℂ → M} {T : Set ℂ} (hT : IsClosed T) (Znew : Finset ℂ)
    (hRead : NativeTrimmedFootprintReadback u σ c s v T Znew)
    (hArea : IntegrableOn (JainFirst.boundaryAreaDensity form v T) T)
    {η : ℝ} (hPositive : η < ∫ z in T, JainFirst.boundaryAreaDensity form v T z) :
    ∃ (B : Set ℂ) (ρ : ℕ → ℕ), IsCompact B ∧ B ⊆ T \ (Znew : Set ℂ) ∧
      StrictMono ρ ∧
      (∀ n, Disjoint (physicalBubbleFootprint (c (ρ n)) (s (ρ n)) B)
        (oldNativeTrimUnion a r S Z (ρ n) n)) ∧
      ∀ᶠ n in atTop, η ≤ ∫ z in
        physicalBubbleFootprint (c (ρ n)) (s (ρ n)) B ∩ oldNativeTrimResidual a r S Z (ρ n) n,
        continuationDensity D (u (σ (ρ n))).map z := by
  obtain ⟨m,hm⟩ := ((tendsto_integral_trimmedBubbleDomain hT Znew hArea).eventually
    (lt_mem_nhds hPositive)).exists
  let B := trimmedBubbleDomain T Znew m
  have hB := trimmedBubbleDomain_isCompact hT Znew m
  have hBS : B ⊆ T \ (Znew : Set ℂ) := fun _ hz ↦
    ⟨hz.1.1,fun hzZ ↦ hz.2 (self_subset_thickening (by positivity) _ hzZ)⟩
  have hMap : MapsTo (planeRescale offset 0) B (F : Set ℂ)ᶜ := fun z _ ↦ by
    simpa only [planeRescale,zero_smul,add_zero,mem_compl_iff,Finset.mem_coe] using hGood
  obtain ⟨A,hA,hAGood,hMaps⟩ :=
    comparable_affine_compact_test_in_old_regular_window hOffset hSmall hB
      F.finite_toSet.isClosed.isOpen_compl hMap
  have hDis : Disjoint A (F : Set ℂ) := Set.disjoint_left.2 fun _ hx hxF ↦ hAGood hx hxF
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
  obtain ⟨ρ,hρ,hρSep⟩ := extraction_forall_of_eventually hSep
  obtain ⟨hStrip,hMass⟩ := hRead B hB hBS
  have hTρ := hρ.tendsto_atTop
  refine ⟨B,ρ,hB,hBS,hρ,hρSep,?_⟩
  filter_upwards [hTρ.eventually hStrip,hTρ.eventually (hMass.eventually (lt_mem_nhds hm))]
    with n hn hM
  have hSub : physicalBubbleFootprint (c (ρ n)) (s (ρ n)) B ⊆
      oldNativeTrimResidual a r S Z (ρ n) n := fun _ hz ↦
    ⟨hn hz,Set.disjoint_left.1 (hρSep n) hz⟩
  simpa only [inter_eq_left.mpr hSub] using hM.le

/-- A smaller-scale analytic candidate attached away from genuine
intrusive old lens centres cannot survive source-fenced maximality.
The original positive residual charge is proved internally. -/
theorem FrozenPayloadFencedPackingCardMaximal.no_smaller_lens_terminal
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    (hMax : FrozenPayloadFencedPackingCardMaximal Q₀ g N)
    (oldFence : ∀ j, NativeAffineSourceFence (P.center j) (P.scale j) (P.domain j))
    (inner : Fin N) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (F : Finset ℂ)
    (hLens : ∀ B : Set ℂ, IsCompact B → Disjoint B (F : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) B)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    (root : ι) (C : NativeTrimmedPayloadChart u P.subsequence (D' root) (p root) (lo root) (hi root) (K root))
    (newFence : NativeAffineSourceFence C.center C.scale C.domain)
    {offset : ℂ} (hGood : offset ∉ F)
    (hOffset : Tendsto (fun n ↦ (C.center n-P.center inner n)/(d n : ℂ)) atTop (𝓝 offset))
    (hSmall : Tendsto (fun n ↦ C.scale n/d n) atTop (𝓝 0)) : False := by
  have hClosed : IsClosed C.domain := by
    rcases C.domain_native with hu | hp
    · rw [hu]; exact isClosed_univ
    · rw [hp]; exact isClosed_le continuous_const continuous_im
  have hPositive : g.η/2 < ∫ z in C.domain, JainFirst.boundaryAreaDensity form C.map C.domain z :=
    (half_lt_self g.positive).trans_le
      ((g.universal root C.terminal.payload C.terminal.confined).trans_eq C.terminal.area)
  obtain ⟨B,ρ,hB,hBS,hρ,_,hCharge⟩ :=
    native_smaller_annular_compact_charge_in_growing_residual
      P.center P.scale P.domain P.attachment inner hd F hLens hGood hOffset hSmall
      hClosed C.exceptional C.tests C.integrable hPositive
  let Q' := Q.refineOriginal ρ hρ
  let C' := C.refine ρ hρ
  exact (FrozenPayloadFencedPackingCardMaximal.no_positive_residual_on_native_complement
    g Q' (R.refineOriginal ρ hρ) hMax (fun j ↦ (oldFence j).refine ρ) root C'
    (newFence.refine ρ) (fun _ ↦ closedStrip) tendsto_id hB hBS)
    ⟨g.η/2,half_pos g.positive,hCharge⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_smaller_annular_compact_charge_in_growing_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_smaller_annular_compact_charge_in_growing_residual

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadFencedPackingCardMaximal.no_smaller_lens_terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadFencedPackingCardMaximal.no_smaller_lens_terminal

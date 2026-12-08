module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalComparable
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensEventual
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatGrowingSmallerActual
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorSmallerTerminal
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorSmallerNormalization
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorSmallerProbe
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorFenced
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorFencedSmallerGeometry

/-! A genuine compact smaller original charge away from occupied lens
points generates a smaller nonconstant chart and contradicts actual
anchored maximality on the same retained shifted level. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness StableExtraction ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem no_compact_actual_fenced_bounded_comparable_off_finite_charge
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hAd : ∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0))
    (hSource : let s := a (level (Q.root inner)) ∘ R.select
      ∀ T : Set ℂ, IsCompact T →
        ∀ᶠ n in atTop, MapsTo (aff (P.center inner n-(s n : ℂ)) (d n)) T OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (F : Finset ℂ) {T : Set ℂ} (hT : IsCompact T) (hTF : T ⊆ (F : Set ℂ)ᶜ)
    {δ : ℝ} (hδ : 0 < δ)
    (hCharge : let s := a (level (Q.root inner)) ∘ R.select
      ∀ᶠ n in atTop, δ ≤ ∫ z in T, (d n)^2 *
        selectedShiftedBubbleDensity u P.subsequence s n
          (aff (P.center inner n-(s n : ℂ)) (d n) z))
    (hBound : let s := a (level (Q.root inner)) ∘ R.select
      ∀ T : Set ℂ, IsCompact T → T ⊆ (F : Set ℂ)ᶜ →
        ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ T,
          ‖fderiv ℝ (compactNeckEuclideanReadback ∘
            (fixedPhysicalGraph (selectedBubbleWindowMap u P.subsequence s n) ∘ L) ∘
            aff (P.center inner n-(s n : ℂ)) (d n)) z‖ ≤ C) :
    False := by
  let hAnchors := oldActual.shapes.anchors
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n - (s n : ℂ)
  have hc : Tendsto c atTop (𝓝 (LInv (p root))) := (hAnchors.anchor inner).1
  obtain ⟨κ,hκ,_,C,hCenter,hScale,hDomain,_,_,hFence,_,_,hMap⟩ :=
    compact_selected_finite_comparable_sphere_actual_chart_of_source_fence u P.subsequence s (D' root) hData
      F (c := c) hd hc hd₀ hSource hB hδ hT hTF hCharge hBound
  let Qr := Q.refineOriginal κ hκ
  let Rr := R.refineOriginal κ hκ
  have hAnchor : NativeAffineRootAnchor (a (level root) ∘ Rr.select)
      C.center C.scale (p root) := by
    rw [hCenter,hScale]
    exact native_signed_root_anchor none (hc.comp hκ.tendsto_atTop)
      (hd₀.comp hκ.tendsto_atTop) (by simp)
  have hCenter' (n : ℕ) : C.center n = P.center inner (κ n) := by
    rw [hCenter]
    dsimp [c]
    abel
  have hOffset : Tendsto (fun n ↦ (C.center n - P.center inner (κ n))/(d (κ n) : ℂ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ by rw [hCenter',sub_self,zero_div]
  have hScale' : Tendsto (fun n ↦ C.scale n/d (κ n)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n ↦ by
      rw [hScale,Function.comp_apply,div_self (hd (κ n)).ne']
  have hAd' := fun j q hq hPt hSc ↦ intermediate_lens_ancestor_rates_refine_eventual
    inner P.scale_nonzero (P.pair inner) hAd hκ j q hq hPt hSc
  have hTest : NativeTrimmedFootprintReadback u (P.subsequence ∘ κ)
      C.center C.scale C.map univ C.exceptional := by simpa only [hDomain] using C.tests
  have hShape : NativePhysicalChartShape C.center C.scale C.domain := by
    rw [hDomain]
    exact hTest.planeShape C.scale_nonzero
  exact FrozenPayloadActualMapPackingCardMaximal.no_adjacent_comparable_terminal g Qr Rr hMax
    (oldActual.refineOriginal hκ) inner (fun n ↦ hd (κ n)) (hInner.comp hκ.tendsto_atTop)
    hAd' root C hFence hShape hMap hAnchor one_ne_zero hOffset hScale'

theorem no_compact_actual_fenced_smaller_off_finite_charge
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner : Fin N) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (F : Finset ℂ)
    (hLens : ∀ B : Set ℂ, IsCompact B → Disjoint B (F : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) B)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    (hSource : let s := a (level (Q.root inner)) ∘ R.select
      ∀ T : Set ℂ, IsCompact T →
        ∀ᶠ n in atTop, MapsTo (aff (P.center inner n-(s n : ℂ)) (d n)) T OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {q : ℂ} (hGood : q ∉ F) {y : ℕ → ℂ} {r : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 0)) {η : ℝ} (hη : 0 < η)
    (hCharge : ∀ᶠ n in atTop, η ≤ ∫ z in
      ball (planeRescale (P.center inner n) (d n) (y n)) (d n*r n),
      continuationBubbleComplexDensity (u (P.subsequence n)) z) :
    False := by
  let hAnchors := oldActual.shapes.anchors
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  obtain ⟨τ,c,ε,W,hτ,_,hε,hc,hε₀,hPt,hSc,hW,hShrink,hGrad⟩ :=
    compact_normalized_smaller_lens_from_original_charge u P.strict s hCut hNeg hPos
      hd (hAnchors.anchor inner).1 hd₀ hy hr hη hCharge
  let b (n : ℕ) := P.center inner n-(s n : ℂ)
  obtain ⟨hb0,ht0⟩ := native_lens_clearance_of_open_compacts (c := b) hd hSource
  have hPt' : Tendsto (fun n ↦ (c n-b (τ n))/(d (τ n) : ℂ)) atTop (𝓝 q) := by
    refine hPt.congr fun n ↦ ?_
    congr 1
    dsimp [b,s]
    abel
  obtain ⟨hb,ht⟩ := native_smaller_plane_clearance_from_lens (b := b ∘ τ) (c := c)
    (fun n ↦ hd (τ n)) hε (hb0.comp hτ.tendsto_atTop)
    (ht0.comp hτ.tendsto_atTop) hPt' hSc
  obtain ⟨κ,C,hκ,hCenter,hScale,hDomain,_,hFence,_,hMap⟩ :=
    compact_trimmed_interior_actual_chart_of_normalized u (P.subsequence ∘ τ) (s ∘ τ) (D' root)
      (hτ.tendsto_atTop.eventually hData) hc hε hε₀ hb ht hW hShrink hGrad (hτ.tendsto_atTop.eventually hB)
  let ρ := τ ∘ κ
  have hρ : StrictMono ρ := hτ.comp hκ
  let Qr := Q.refineOriginal ρ hρ
  let Rr := R.refineOriginal ρ hρ
  have hAnchor : NativeAffineRootAnchor (a (level root) ∘ Rr.select) C.center C.scale (p root) := by
    rw [hCenter,hScale]
    exact native_signed_root_anchor none (hc.comp hκ.tendsto_atTop)
      (hε₀.comp hκ.tendsto_atTop) (by simp)
  have hPoint : Tendsto (fun n ↦ (C.center n - P.center inner (ρ n))/(d (ρ n) : ℂ)) atTop (𝓝 q) := by
    rw [hCenter]
    exact hPt.comp hκ.tendsto_atTop
  have hSmall : Tendsto (fun n ↦ C.scale n/d (ρ n)) atTop (𝓝 0) := by
    rw [hScale]
    exact hSc.comp hκ.tendsto_atTop
  have hLens' (T : Set ℂ) (hT : IsCompact T) (hTF : Disjoint T (F : Set ℂ)) (m : ℕ) :=
    hρ.tendsto_atTop.eventually (hLens T hT hTF m)
  have hTest : NativeTrimmedFootprintReadback u ((P.subsequence ∘ τ) ∘ κ)
      C.center C.scale C.map univ C.exceptional := by simpa only [hDomain] using C.tests
  have hShape : NativePhysicalChartShape C.center C.scale C.domain := by
    rw [hDomain]
    exact hTest.planeShape C.scale_nonzero
  exact FrozenPayloadActualMapPackingCardMaximal.no_smaller_lens_terminal g Qr Rr hMax
    (oldActual.refineOriginal hρ) inner (fun n ↦ hd (ρ n)) F hLens' root C hFence hShape hMap hAnchor
    hGood hPoint hSmall

/-- Actual smaller charged balls whose finite lens point is outside the
old intrusions cannot coexist with the retained compact maximal
packing. The developing scale and compact tests are built from the
original native measures, rather than supplied as premises. -/
theorem no_compact_actual_fenced_smaller_off_finite_real_footprint
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner : Fin N) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (F : Finset ℂ)
    (hLens : ∀ B : Set ℂ, IsCompact B → Disjoint B (F : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) B)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    (hSource : let s := a (level (Q.root inner)) ∘ R.select
      ∀ T : Set ℂ, IsCompact T →
        ∀ᶠ n in atTop, MapsTo (aff (P.center inner n-(s n : ℂ)) (d n)) T OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {q : ℂ} (hGood : q ∉ F) {y : ℕ → ℂ} {r : ℕ → ℝ}
    (hy : Tendsto y atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 0)) {η : ℝ} (hη : 0 < η)
    (hCharge : let s := a (level (Q.root inner)) ∘ R.select
      ∀ᶠ n in atTop,
        let U := originalNeckProbeFootprint Complex.equivRealProdCLM (s n)
          (ball (planeRescale (P.center inner n-(s n : ℂ)) (d n) (y n)) (d n*r n))
        U ⊆ closedStrip ∧ η ≤ ∫ z in U, continuationDensity D (u (P.subsequence n)).map z) :
    False := by
  let s := a (level (Q.root inner)) ∘ R.select
  apply no_compact_actual_fenced_smaller_off_finite_charge g Q R hMax oldActual hCut hNeg hPos
    inner hd hd₀ F hLens hSource hData hB hGood hy hr hη
  filter_upwards [hCharge] with n hn
  have hh := integral_original_complex_smaller_neck_probe (u (P.subsequence n))
    (s n) (P.center inner n-(s n : ℂ)) (y n) (d n) (d n*r n) hn.1
  have hSum : (s n : ℂ)+(P.center inner n-(s n : ℂ)) = P.center inner n := by abel
  rw [hSum] at hh
  exact hn.2.trans_eq hh


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.no_compact_actual_fenced_bounded_comparable_off_finite_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.no_compact_actual_fenced_bounded_comparable_off_finite_charge

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.no_compact_actual_fenced_smaller_off_finite_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.no_compact_actual_fenced_smaller_off_finite_charge

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.no_compact_actual_fenced_smaller_off_finite_real_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.no_compact_actual_fenced_smaller_off_finite_real_footprint

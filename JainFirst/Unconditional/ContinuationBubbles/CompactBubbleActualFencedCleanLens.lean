module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorFencedMaximal
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorFencedUnbounded

/-! Per-clean-fixed-lens no charge on the literal compact physical
sequence. The two real possibilities are considered as original
limits: finite-puncture comparable nonconstant sphere, or true smaller
Hofer blow-up at a point not occupied by any represented old chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness StableExtraction ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => StableExtraction.planeRescale

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem compact_actual_fenced_clean_fixed_lens_native_mass_tendsto_zero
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
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hAd : ∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0))
    (F : Finset ℂ) (h0 : (0 : ℂ) ∈ F)
    (hLens : ∀ B : Set ℂ, IsCompact B → Disjoint B (F : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) B)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    (hSource : let s := a (level (Q.root inner)) ∘ R.select
      ∀ T : Set ℂ, IsCompact T →
        ∀ᶠ n in atTop, MapsTo (aff (P.center inner n-(s n : ℂ)) (d n)) T OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {T : Set ℂ} (hT : IsCompact T) (hTF : T ⊆ (F : Set ℂ)ᶜ) :
    let s := a (level (Q.root inner)) ∘ R.select
    Tendsto (fun n ↦ ∫ z in T, (d n)^2 * selectedShiftedBubbleDensity u P.subsequence s n
      (planeRescale (P.center inner n-(s n : ℂ)) (d n) z)) atTop (𝓝 0) := by
  let hAnchors := oldActual.shapes.anchors
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n : ℂ)
  have hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm (p root))) :=
    (hAnchors.anchor inner).1
  let mass (n : ℕ) := ∫ z in T, (d n)^2 *
    selectedShiftedBubbleDensity u P.subsequence s n (planeRescale (c n) (d n) z)
  change Tendsto mass atTop (𝓝 0)
  apply tendsto_order.2
  refine ⟨fun b hb ↦ Eventually.of_forall fun n ↦ hb.trans_le ?_,?_⟩
  · exact integral_nonneg (fun _ ↦ mul_nonneg (sq_nonneg (d n))
      ((selected_shifted_bubble_density_control u P.subsequence s n).2.1 _))
  intro δ hδ
  by_contra hFail
  have hFreq : ∃ᶠ n in atTop, δ ≤ mass n :=
    (not_eventually.1 hFail).mono fun _ hn ↦ le_of_not_gt hn
  obtain ⟨τ,hτ,hCharge⟩ := extraction_of_frequently_atTop hFreq
  let Qr := Q.refineOriginal τ hτ
  let Rr := R.refineOriginal τ hτ
  have hAd' := fun j q hq hPt hSc ↦ intermediate_lens_ancestor_rates_refine_eventual
    inner P.scale_nonzero (P.pair inner) hAd hτ j q hq hPt hSc
  have hτT := hτ.tendsto_atTop
  let grad (n : ℕ) (z : ℂ) :=
    ‖fderiv ℝ (compactNeckEuclideanReadback ∘
      (fixedPhysicalGraph (selectedBubbleWindowMap u P.subsequence s n) ∘ L) ∘
      planeRescale (c n) (d n)) z‖
  by_cases hBound : ∀ U : Set ℂ, IsCompact U → U ⊆ (F : Set ℂ)ᶜ →
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ U, grad (τ n) z ≤ C
  · exact no_compact_actual_fenced_bounded_comparable_off_finite_charge
      g Qr Rr hMax (oldActual.refineOriginal hτ) inner (fun n ↦ hd (τ n)) (hd₀.comp hτT)
      (hInner.comp hτT) hAd' (fun T hT ↦ hτT.eventually (hSource T hT))
      (hτT.eventually hData) (hτT.eventually hB)
      F hT hTF hδ (Eventually.of_forall hCharge) hBound
  · push Not at hBound
    obtain ⟨U,hU,hUF,hBad⟩ := hBound
    have hBad' : ¬∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ U, grad (τ n) z ≤ C := by
      push Not
      exact hBad
    obtain ⟨η,hη,κ,z,y,r,hκ,hz,hY,hR,hMass⟩ :=
      compact_selected_fenced_finite_comparable_unbounded_probe u (P.subsequence ∘ τ) (s ∘ τ) (D' root)
        (hτT.eventually hData) F h0 (c := c ∘ τ)
        (fun n ↦ hd (τ n)) (hc.comp hτT) (hd₀.comp hτT)
        (fun T hT ↦ hτT.eventually (hSource T hT)) hU hUF hBad'
    let ρ := τ ∘ κ
    have hρ : StrictMono ρ := hτ.comp hκ
    have hρT := hρ.tendsto_atTop
    let Q' := Q.refineOriginal ρ hρ
    let R' := R.refineOriginal ρ hρ
    exact no_compact_actual_fenced_smaller_off_finite_real_footprint g Q' R' hMax
      (oldActual.refineOriginal hρ) hCut hNeg hPos inner (fun n ↦ hd (ρ n)) (hd₀.comp hρT) F
      (fun U hU hUF m ↦ hρT.eventually (hLens U hU hUF m))
      (fun T hT ↦ hρT.eventually (hSource T hT))
      (hρT.eventually hData) (hρT.eventually hB) hz hY hR hη hMass

/-- The energy of any fixed compact interior lens test away from all
actual finite intrusive points tends to zero on the original retained
sequence. This does not yet assert the area bound on the entire
annulus with growing cuts. -/
theorem compact_actual_fenced_clean_fixed_lens_physical_mass_tendsto_zero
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
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hAd : ∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0))
    (F : Finset ℂ) (h0 : (0 : ℂ) ∈ F)
    (hLens : ∀ B : Set ℂ, IsCompact B → Disjoint B (F : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) B)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    (hSource : let s := a (level (Q.root inner)) ∘ R.select
      ∀ T : Set ℂ, IsCompact T →
        ∀ᶠ n in atTop, MapsTo (aff (P.center inner n-(s n : ℂ)) (d n)) T OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {T : Set ℂ} (hT : IsCompact T) (hTF : T ⊆ (F : Set ℂ)ᶜ) :
    Tendsto (fun n ↦ ∫ z in physicalBubbleFootprint (P.center inner n) (d n) T,
      continuationDensity D (u (P.subsequence n)).map z) atTop (𝓝 0) := by
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n : ℂ)
  have hs (n : ℕ) : (s n : ℂ)+c n = P.center inner n := by dsimp [c]; abel
  have hTendsto := compact_actual_fenced_clean_fixed_lens_native_mass_tendsto_zero
    g Q R hMax oldActual hCut hNeg hPos inner hd hd₀ hInner hAd F h0 hLens hSource hData hB hT hTF
  refine hTendsto.congr' ?_
  filter_upwards [hSource T hT] with n hn
  have hStrip : physicalBubbleFootprint ((s n : ℂ)+c n) (d n) T ⊆ closedStrip := by
    rintro _ ⟨x,⟨z,hz,rfl⟩,rfl⟩
    have hL : L ((s n : ℂ)+c n+(d n : ℂ)*z) =
        L (planeRescale (c n) (d n) z)+(s n,0) := by
      rw [show (s n : ℂ)+c n+(d n : ℂ)*z =
          planeRescale (c n) (d n) z+(s n : ℂ) by
        simp only [planeRescale,Complex.real_smul]; abel,map_add]
      rfl
    rw [hL]
    change (L (planeRescale (c n) (d n) z)+(s n,0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact Ioo_subset_Icc_self (hn hz)
  have hRead := integral_selected_native_affineFootprint u P.subsequence s n hT.measurableSet
    (c n) (hd n).ne' hStrip
  rw [hs n] at hRead
  exact hRead.symm


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_fenced_clean_fixed_lens_native_mass_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_fenced_clean_fixed_lens_native_mass_tendsto_zero

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_fenced_clean_fixed_lens_physical_mass_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_fenced_clean_fixed_lens_physical_mass_tendsto_zero

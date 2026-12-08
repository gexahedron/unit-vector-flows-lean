module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactBoundaryPaddedChoice
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactAncestorGaps

/-! Actual compact signed vacant intervals have arbitrarily small
whole padded half-annulus mass. Their original positive charge is
excluded by the finite old packing on the same strict selected clock.
There is no assumption of total residual vanishing. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralSmallEnergy ContinuationCentralEquationPassage
  StableExtraction Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 14000000

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval, Dart E → UnitSphere)}


variable {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem compact_actual_signed_vacant_padded_half_annuli_small_mass
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hp : (p (Q.root inner)).2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {c : ℕ → ℂ} (hReal : ∀ n,(c n).im = 0) (hc : Tendsto c atTop (𝓝 0))
    (hCentre : P.center inner = fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) +
      LInv (boundarySourceAffine top (p (Q.root inner)) (c n)))
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n,0 < width i n)
    (hRad : ∀ i j,i < j → RadialBelow (width i) (width j))
    (hFirst : ∀ᶠ n in atTop,width 0 n = |P.scale inner n|)
    (hOuter : ∀ j, NativeAffineParent P.center P.scale P.attachment inner j →
      ∃ γ > 0, ∀ᶠ n in atTop, γ*width (Fin.last m) n ≤ |P.scale j n|)
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ), (∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (width i.castSucc) d → RadialBelow d (width i.succ) →
      ∀ j,RadialBelow (nativeRadialDistance P.center inner j (width 0)) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j (width 0)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (i : Fin m) (hOuter₀ : Tendsto (width i.succ) atTop (𝓝 0))
    {x : X} (hx : x ∈ (if top then L₁ else L₀)) {parent : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x))
    {rParent : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence
        (a (level (Q.root inner)) ∘ R.select) n (boundarySourceAffine top (p (Q.root inner))
          (c n + ((width i.succ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ a₀ > 0, ∃ b₀ > 0, ∀ A ≥ a₀, ∀ b ∈ Ioo 0 b₀, ∀ᶠ n in atTop,
      let E := boundaryNeckHalfAnnulus (c n) (width i.castSucc n*A/2) (2*(width i.succ n*b))
      let W := originalNeckProbeFootprint (boundarySourceAffine top (p (Q.root inner)))
        (a (level (Q.root inner)) (R.select n)) E
      W ⊆ closedStrip ∧ volume.real E + (∫ z in W, continuationDensity D (u (P.subsequence n)).map z) < θ := by
  let root := Q.root inner
  let σ := P.subsequence
  let s := a (level root) ∘ R.select
  have hBrane : CompactRemovalBraneAt (if top then L₁ else L₀) := by
    cases top
    · exact hL
    · exact hU
  have hRadI := hRad i.castSucc i.succ (by change i.val < i.val+1; omega)
  have hClean := compact_packed_signed_clean_ring_in_each_gap_of_ancestor_bound
    g Q R hMax oldActual inner top hL hU hCut hNeg hPos hp hData hReal hc hCentre
    width hw hRad hFirst hOuter hGap hB i
  rcases compact_selected_signed_padded_mass_or_strict_original_charge
    u σ s (D' root) top hBrane hp hData hx hc (hw i.castSucc) (hw i.succ) hOuter₀ hRadI
    hReal hParent hrParent hOut hθ with h | h
  · exact h
  · exfalso
    obtain ⟨δ,hδ,τ,z,d,hτ,_,hD,hD₀,hSmall,hLarge,hPay⟩ := h
    obtain ⟨κ,hκ,hStrip,hZero⟩ := hClean τ d hτ (fun n ↦ (hD n).2.1) hD₀ hSmall hLarge
    let A := boundarySourceAffine top (p root)
    let Q (n : ℕ) := originalNeckProbeFootprint A (s (τ (κ n)))
      (planeRescale (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
    have hQm (n : ℕ) : MeasurableSet (Q n) := by
      have hR : Continuous (planeRescale (c (τ (κ n))) (d (κ n))) := by
        unfold planeRescale
        fun_prop
      have hB : Continuous (fun q ↦ A q + (s (τ (κ n)), (0 : ℝ))) :=
        (boundarySourceAffine_smooth top (p root)).continuous.add continuous_const
      exact ((nativeBoundaryProbeRing_compact.image hR).image hB).measurableSet
    have hMass : ∀ᶠ n in atTop, δ ≤ ∫ q in Q n, continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map q := by
      filter_upwards [hStrip,hκ.tendsto_atTop.eventually hPay] with n hn hPayN
      have hSub : originalNeckProbeFootprint A (s (τ (κ n))) (boundaryNeckProbe (c (τ (κ n))) (z (κ n)))
          ⊆ Q n := by
        apply image_mono
        rw [(hD (κ n)).1]
        exact native_boundary_probe_subset_fixed_rescaled_ring (hReal (τ (κ n)))
          ((hD (κ n)).1 ▸ (hD (κ n)).2.1)
      have hNonneg : ∀ᵐ q ∂volume.restrict (Q n), 0 ≤ continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map q := by
        filter_upwards [ae_restrict_mem (hQm n),ae_restrict_of_ae (closedStrip_ae_le_openStrip hn)]
          with z hz hO
        exact (u ((σ ∘ τ ∘ κ) n)).density_nonneg (hO hz)
      exact hPayN.2.trans (setIntegral_mono_set
        ((continuationDensity_integrable_closed (u ((σ ∘ τ ∘ κ) n))).mono_set hn) hNonneg hSub.eventuallySubset)
    obtain ⟨n,hn,hn'⟩ := (hMass.and (hZero.eventually (Iio_mem_nhds hδ))).exists
    exact (not_lt_of_ge hn) hn'


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_signed_vacant_padded_half_annuli_small_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_signed_vacant_padded_half_annuli_small_mass

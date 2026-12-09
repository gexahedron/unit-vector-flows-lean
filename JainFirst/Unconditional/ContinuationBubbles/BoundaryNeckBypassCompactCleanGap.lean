module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryStrictDiagonalFlexible
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckProbeFixedRing

/-! Compact signed adjacent necks: strict intermediate mismatch charge
is ruled out by the original energy of a single clean compact test at
each valid intervening scale, using the actual parent and child ray
thresholds. No total-annulus identity is needed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage StableExtraction Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option Elab.async false

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

/-- This factor only consumes vanishing native original mass on one
compact ring off zero at every possible strict middle width. It is
therefore suitable for the adjacent gap after subtracting known old
bubbles in the analytic maximality proof. -/
theorem compact_boundary_neck_marks_equal_of_original_clean_ring_mass_on_actual_rays
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    (upper : Bool) (hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀))
    {p : R2} (hp : p.2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u σ s D' p) {x y : X}
    (hx : x ∈ (if upper then L₁ else L₀))
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hReal : ∀ n, (c n).im = 0)
    {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0 : ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (boundarySourceAffine upper p (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild, Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
      (boundarySourceAffine upper p (c n + ((ε n*R : ℝ) : ℂ)))) atTop (𝓝 (child R)))
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let Q (n : ℕ) := originalNeckProbeFootprint (boundarySourceAffine upper p) (s (τ (κ n)))
          (planeRescale (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, Q n ⊆ closedStrip) ∧ Tendsto (fun n ↦
          ∫ q in Q n, continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map q) atTop (𝓝 0)) :
    x = y := by
  rcases compact_selected_boundary_mark_or_strict_diagonal_charge_flexible u σ s D' upper hBrane hp hData hx
      hc hε hρ hε₀ hρ₀ hRatio hReal hParent hChild hrParent hOut hIn with h | h
  · exact h
  · exfalso
    obtain ⟨δ,hδ,τ,z,d,hτ,_,hD,hD₀,hSmall,hLarge,hPay⟩ := h
    obtain ⟨κ,hκ,hStrip,hZero⟩ := hClean τ d hτ (fun n ↦ (hD n).2.1) hD₀ hSmall hLarge
    let B := boundarySourceAffine upper p
    let Q (n : ℕ) := originalNeckProbeFootprint B (s (τ (κ n)))
      (planeRescale (c (τ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
    have hQm (n : ℕ) : MeasurableSet (Q n) := by
      have hR : Continuous (planeRescale (c (τ (κ n))) (d (κ n))) := by
        unfold planeRescale
        fun_prop
      have hB : Continuous (fun q ↦ B q + (s (τ (κ n)), (0 : ℝ))) :=
        (boundarySourceAffine_smooth upper p).continuous.add continuous_const
      exact ((nativeBoundaryProbeRing_compact.image hR).image hB).measurableSet
    have hMass : ∀ᶠ n in atTop, δ ≤ ∫ q in Q n, continuationDensity D (u ((σ ∘ τ ∘ κ) n)).map q := by
      filter_upwards [hStrip,hκ.tendsto_atTop.eventually hPay] with n hn hPayN
      have hSub : originalNeckProbeFootprint B (s (τ (κ n))) (boundaryNeckProbe (c (τ (κ n))) (z (κ n)))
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

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_neck_marks_equal_of_original_clean_ring_mass_on_actual_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_neck_marks_equal_of_original_clean_ring_mass_on_actual_rays

module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.TailMass
public import JainFirst.Floer.NativeStripFiniteNeckCloseness
public import JainFirst.Floer.HamiltonianBreakConfinement
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.StripBreakPhysicalCuts

/-! Exterior confinement for the original (already translated) strip
sequence: genuine asymptotic chord paths anchor both ends, even when the
entire limiting energy is in the inserted disc. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {input output : HamiltonianChord D L₀ L₁}

/-- Actual exterior values at and beyond fixed cuts approach the whole
original chords uniformly. One can choose the cuts farther than the
fixed insertion and its cutoff, rather than passing to a subsequence. -/
theorem exteriorClose_of_boundedDiscCapture
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hω : form.IsSymplectic)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hDisc : IsDiscrete (L₀ ∩ chordFlow D 0 1 ⁻¹' L₁))
    (u : ℕ → Strip D input output) (B : ℝ) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hCapture : ∀ η > (0 : ℝ), ∃ K : ℕ → Set ℂ, ∀ᶠ n in atTop,
      MeasurableSet (K n) ∧ (∀ z ∈ K n, |z.re| ≤ B) ∧
        (u n).energy - ∫ z in K n, (u n).complexDensity z < η)
    (R : ℝ) (hR : B + 3 ≤ R) :
    (∀ η > 0, ∀ᶠ n in atTop, ∀ s ≤ stripParameter (-R), ∀ t : ChordInterval,
      dist ((u n).map (s,t)) (output.val t) < η) ∧
    (∀ η > 0, ∀ᶠ n in atTop, ∀ s ≥ stripParameter R, ∀ t : ChordInterval,
      dist ((u n).map (s,t)) (input.val t) < η) := by
  have hMass := exteriorMassSmall_of_boundedDiscCapture u B hCapture
  have hMassL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Iic (-R),
      (u n).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hMass η hη] with n hn s hs
    have h : R ≤ -s := by linarith only [mem_Iic.1 hs]
    exact hn s (hR.trans (h.trans (neg_le_abs _)))
  have hMassR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Ici R,
      (u n).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hMass η hη] with n hn s hs
    exact hn s (hR.trans ((mem_Ici.1 hs).trans (le_abs_self _)))
  have hC₀ : IsCompact L₀ := hL₀ ▸ isCompact_range hj₀.isEmbedding.continuous
  have hC₁ : IsClosed L₁ := hL₁ ▸ (isCompact_range hj₁.isEmbedding.continuous).isClosed
  have hWidthL := hamiltonianStrip_inverse_flow_width_of_local_mass he he' hω hj₀ hj₁ hL₀ hL₁
    u hA (core := fun _ ↦ Iic (-R)) hMassL
  have hWidthR := hamiltonianStrip_inverse_flow_width_of_local_mass he he' hω hj₀ hj₁ hL₀ hL₁
    u hA (core := fun _ ↦ Ici R) hMassR
  exact hamiltonianStrip_eventually_exterior_close_of_inverse_flow_width
    hω.isNondegenerate hC₀ hC₁ hDisc u (fun _ ↦ stripParameter (-R)) (fun _ ↦ stripParameter R)
    (inverse_flow_width_on_compact_neck hω.isNondegenerate u (fun _ ↦ Iic (-R))
      (fun _ ↦ Iic (stripParameter (-R)))
      (fun _ _ h ↦ stripParameter_strictMono.le_iff_le.mp (mem_Iic.1 h)) hWidthL)
    (inverse_flow_width_on_compact_neck hω.isNondegenerate u (fun _ ↦ Ici R)
      (fun _ ↦ Ici (stripParameter R))
      (fun _ _ h ↦ stripParameter_strictMono.le_iff_le.mp (mem_Ici.1 h)) hWidthR)

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.exteriorClose_of_boundedDiscCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.exteriorClose_of_boundedDiscCapture

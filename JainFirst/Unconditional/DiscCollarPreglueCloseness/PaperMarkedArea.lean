module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PaperNative
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.MarkedDiscArea
import all JainFirst.StripBubble3Boundary

/-! In the native disc comparison the captured area is the literal area
of the published original marked disc. Smoothness and integrability of its
exact half-plane chart are supplied by the actual source reparametrization. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
  {x : HamiltonianChord D (range j₀) (range j₁)} {upper : Bool}

local notation "HP" => upperHalfPlane

theorem nativeWholeSquareClose_of_originalMarkedDiscArea
    (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hDiscrete : IsDiscrete (range j₀ ∩ chordFlow D 0 1 ⁻¹' range j₁))
    (d : AttachedDisc x upper) (u : ℕ → Strip D x x) (s : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hBody : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      (chordStationaryStrip D x).complexMap atTop (complexStrip \ {boundaryAffine upper s 1 0}))
    (hVal : ∀ z ∈ HP,
      Tendsto (fun p : ℕ × ℂ ↦ (u p.1).complexMap (boundaryAffine upper s (ε p.1) p.2))
        (atTop ×ˢ 𝓝[HP] z) (𝓝 (d.disc ((d.mark : ℂ) * standardCayley z))))
    (hJet : ∀ q k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I q ∘
        (u n).complexMap ∘ boundaryAffine upper s (ε n)) HP)
      (iteratedFDerivWithin ℝ k (extChartAt I q ∘
        (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z))) HP)
      atTop (HP ∩ (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) ⁻¹' (extChartAt I q).source))
    (hTotal : Tendsto (fun n ↦ (u n).energy) atTop (𝓝 (d.disc.area form))) :
    Tendsto (fun n ↦ dist (u n).map (compactifiedMap hω.isNondegenerate d s (hε n)))
      atTop (𝓝 0) := by
  obtain ⟨hv, hI, hArea⟩ := actualMarkedDisc_halfPlane_smooth_area (form := form) d
  apply nativeWholeSquareClose_of_originalOneDiscConvergence hω he he' hj₀ hj₁ hDiscrete
    d u s hε hε₀ hBody
  exact ⟨hv,hVal,hJet,hI,hArea.symm ▸ hTotal⟩

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_originalMarkedDiscArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_originalMarkedDiscArea

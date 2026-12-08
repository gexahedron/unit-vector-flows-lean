module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.CoreExteriorAssembly
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PhysicalOutsideAssembly
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.RadialFromCapture
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.CaptureToTails
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.MixedFilterReadback

public import JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.StripBubble3Boundary

/-! A sequence on the original retained strip datum which converges to the
fixed marked disc and whose energy is accounted for by that disc is
uniformly close on the whole compactified square. The actual compact body,
the insertion neck, the cutoff transition, and both infinite tails all use
the same physical centre, dilation, marked disc and complete chord. -/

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

theorem nativeWholeSquareClose_of_originalOneDiscConvergence
    (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hDiscrete : IsDiscrete (range j₀ ∩ chordFlow D 0 1 ⁻¹' range j₁))
    (d : AttachedDisc x upper) (u : ℕ → Strip D x x) (s : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hBody : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      (chordStationaryStrip D x).complexMap atTop (complexStrip \ {boundaryAffine upper s 1 0}))
    (hDisc : let v (z : ℂ) := d.disc ((d.mark : ℂ) * standardCayley z)
      ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v HP ∧
      (∀ z ∈ HP,
        Tendsto (fun p : ℕ × ℂ ↦ (u p.1).complexMap (boundaryAffine upper s (ε p.1) p.2))
          (atTop ×ˢ 𝓝[HP] z) (𝓝 (v z))) ∧
      (∀ q k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I q ∘
          (u n).complexMap ∘ boundaryAffine upper s (ε n)) HP)
        (iteratedFDerivWithin ℝ k (extChartAt I q ∘ v) HP)
        atTop (HP ∩ v ⁻¹' (extChartAt I q).source)) ∧
      IntegrableOn (boundaryAreaDensity form v HP) HP ∧
      Tendsto (fun n ↦ (u n).energy) atTop
        (𝓝 (∫ z in HP, boundaryAreaDensity form v HP z))) :
    Tendsto (fun n ↦ dist (u n).map (compactifiedMap hω.isNondegenerate d s (hε n)))
      atTop (𝓝 0) := by
  obtain ⟨hv,hVal,hJet,hI,hTot⟩ := hDisc
  have hCapture := discCoreExhaustion_of_originalJets hω he.isEmbedding he' u upper s
    hε hε₀ hv hVal hJet hI hTot
  have hRescaled : TendstoLocallyUniformlyOn
      (fun n z ↦ (u n).complexMap (boundaryAffine upper s (ε n) z))
      (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) atTop HP :=
    locallyUniformOn_of_native_mixedFilter (l := (atTop : Filter ℕ)) (S := HP)
      (F := fun n z ↦ (u n).complexMap (boundaryAffine upper s (ε n) z))
      hv.continuousOn hVal
  have hRadial := nativeDiscAnnulusClose_from_originalCapture hω he he' hj₀ hj₁
    x u upper s hε hε₀ hBody hCapture
  obtain ⟨A,hA⟩ := hTot.bddAbove_range
  let c := boundaryAffine upper s 1 0
  let L := |c.re| + 1 + 3
  have hBounded := boundedDiscCapture_of_originalSmallExterior u c hε₀ hCapture
  obtain ⟨hLeft,hRight⟩ := exteriorClose_of_boundedDiscCapture he he' hω hj₀ hj₁
    rfl rfl hDiscrete u (|c.re| + 1) (fun n ↦ hA (mem_range_self n)) hBounded L le_rfl
  have hExterior := nativePhysicalOutside_of_originalAnnulus_and_exterior
    hω u upper s L ε hBody hLeft hRight hRadial
  exact nativeWholeSquareClose_of_core_and_chordExterior hω d u s hε hε₀ hRescaled hExterior

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_originalOneDiscConvergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeWholeSquareClose_of_originalOneDiscConvergence

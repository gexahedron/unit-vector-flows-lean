module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.StraightenedJets
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.CoreMass
public import JainFirst.StripBubble4Regularity
public import JainFirst.HamiltonianBubbleTransport
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! The original physical disc has the same normalized energy before
and after the literal inverse-flow comparison. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

local notation "HP" => boundaryHalfPlane

theorem discCoreMassTendsto_of_originalJets
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (u : ℕ → Strip D input output) (upper : Bool) (s : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {v : ℂ → M} (hv : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v HP)
    (hVal : ∀ x ∈ HP,
      Tendsto (fun p : ℕ × ℂ ↦ (u p.1).complexMap (boundaryAffine upper s (ε p.1) p.2))
        (atTop ×ˢ 𝓝[HP] x) (𝓝 (v x)))
    (hJet : ∀ q k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I q ∘
        (u n).complexMap ∘ boundaryAffine upper s (ε n)) HP)
      (iteratedFDerivWithin ℝ k (extChartAt I q ∘ v) HP)
      atTop (HP ∩ v ⁻¹' (extChartAt I q).source))
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ HP) :
    Tendsto (fun n ↦ ∫ z in boundaryAffine upper s (ε n) '' K, (u n).complexDensity z)
      atTop (𝓝 (∫ z in K, boundaryAreaDensity form v HP z)) := by
  let b : ℝ := if upper then 1 else 0
  let φ := chordFlowDiffeomorph D hω b 0
  let v₀ := chordFlow D b 0 ∘ v
  have hv₀ : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v₀ HP := φ.contMDiff.comp_contMDiffOn hv
  have hJ := discCoreStraightenedJets_of_original hω he' u upper s hε hε₀ hv hVal hJet
  let L₀ := continuousMultilinearCurryFin0 ℝ ℂ W
  have hval : TendstoLocallyUniformlyOn (fun n ↦ e ∘
      (chordFlowStraightenedStrip hω (u n)).complexMap ∘ boundaryAffine upper s (ε n))
      (e ∘ v₀) atTop HP := by
    simpa only [L₀, v₀, b, Function.comp_def, continuousMultilinearCurryFin0_apply,
      iteratedFDerivWithin_zero_apply] using
      L₀.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hJ 0)
  have hder := HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
    (uniqueDiffOn_setOfPred_le_im 0) (hJ 1)
  have hMass := discCoreMassTendsto_of_straightenedJets hω he he' u upper s hε hε₀
    (hv₀.of_le (by simp)) hval hder hK hKS
  have hArea : (∫ z in K, boundaryAreaDensity form v₀ HP z) =
      ∫ z in K, boundaryAreaDensity form v HP z := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    change boundaryAreaDensity form (φ ∘ v) HP z = _
    rw [boundaryAreaDensity_comp_diffeomorph φ form (S := HP)
      (uniqueDiffOn_setOfPred_le_im 0) hv (hKS hz)]
    rw [chordFlowDiffeomorph_mpullback]
  rwa [← hArea]

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.discCoreMassTendsto_of_originalJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.discCoreMassTendsto_of_originalJets

module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.CoreReadback
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.ExteriorMass

/-! Exact exhaustion at the retained disc scale. All constants are
measured with the same original strip energy and actual half-plane disc. -/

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

theorem discCoreExhaustion_of_originalJets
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
    (hI : IntegrableOn (boundaryAreaDensity form v HP) HP)
    (hTotal : Tendsto (fun n ↦ (u n).energy) atTop
      (𝓝 (∫ z in HP, boundaryAreaDensity form v HP z))) :
    ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ S : Set ℂ,
      S ⊆ (closedBall (boundaryAffine upper s 1 0) (ε n * R))ᶜ →
      (∫ z in S,(u n).complexDensity z) < η := by
  let K (k : ℕ) := HP ∩ closedBall (0 : ℂ) ((k : ℝ) + 1)
  let m (k : ℕ) := ∫ z in K k, boundaryAreaDensity form v HP z
  have hClosed : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have hEx : Tendsto m atTop (𝓝 (∫ z in HP, boundaryAreaDensity form v HP z)) := by
    have H := tendsto_integral_closedBall_nat (hI.integrable_indicator hClosed.measurableSet)
    simpa only [m,K,setIntegral_indicator hClosed.measurableSet,
      integral_indicator hClosed.measurableSet,inter_comm] using H
  have hCore (k : ℕ) : Tendsto (fun n ↦ ∫ z in boundaryAffine upper s (ε n) '' K k,
      (u n).complexDensity z) atTop (𝓝 (m k)) :=
    discCoreMassTendsto_of_originalJets hω he he' u upper s hε hε₀ hv hVal hJet
      ((isCompact_closedBall _ _).inter_left hClosed) inter_subset_left
  exact smallOriginalMass_outside_discFootprint u upper s hε hTotal m hEx hCore

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.discCoreExhaustion_of_originalJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.discCoreExhaustion_of_originalJets

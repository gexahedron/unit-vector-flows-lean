module

public import JainFirst.StripBubble4Area
public import JainFirst.ChordFlowConcentrationDensity

/-! Compact core energy at the original microscopic disc scale, before
any diagonal choice of subsequence or new normalization. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

local notation "HP" => boundaryHalfPlane

/-- Embedded C¹ convergence in the actual inverse-flow coordinates
implies native energy convergence on the genuine compact disc cores.
The target half-plane map is the given limit and the source is the exact
physical affine footprint in the unstraightened strip. -/
theorem discCoreMassTendsto_of_straightenedJets
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (u : ℕ → Strip D input output) (upper : Bool) (s : ℝ)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {v : ℂ → M} (hv : ContMDiffOn 𝓘(ℝ,ℂ) I 1 v HP)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ e ∘
      (chordFlowStraightenedStrip hω (u n)).complexMap ∘ boundaryAffine upper s (ε n))
      (e ∘ v) atTop HP)
    (hder : TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘
      (chordFlowStraightenedStrip hω (u n)).complexMap ∘ boundaryAffine upper s (ε n)) HP)
      (fderivWithin ℝ (e ∘ v) HP) atTop HP)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ HP) :
    Tendsto (fun n ↦ ∫ z in boundaryAffine upper s (ε n) '' K, (u n).complexDensity z)
      atTop (𝓝 (∫ z in K, boundaryAreaDensity form v HP z)) := by
  let w (n : ℕ) := (chordFlowStraightenedStrip hω (u n)).complexMap ∘ boundaryAffine upper s (ε n)
  have hg (n : ℕ) : ContDiff ℝ 1 (boundaryAffine upper s (ε n)) := by
    cases upper
    · change ContDiff ℝ 1 (fun z : ℂ ↦ (s : ℂ) + ((ε n : ℝ) : ℂ) * z)
      fun_prop
    · change ContDiff ℝ 1 (fun z : ℂ ↦ (s : ℂ) + Complex.I - ((ε n : ℝ) : ℂ) * z)
      fun_prop
  have hw (m : ℕ) : ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ,ℂ) I 1 (w n)
      (HP ∩ ball 0 ((m : ℝ) + 2)) := by
    have ht : Tendsto (fun n ↦ ε n * ((m : ℝ) + 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hε₀.mul_const ((m : ℝ) + 2)
    filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
    have hg' : MapsTo (boundaryAffine upper s (ε n)) (HP ∩ ball 0 ((m : ℝ) + 2))
        complexStrip := fun z hz ↦ boundaryAffine_mem_strip upper s (hε n).le hn.le
      ⟨hz.1, ball_subset_closedBall hz.2⟩
    exact ((chordFlowStraightenedStrip hω (u n)).complexMap_smooth.of_le (by simp)).comp
      (contMDiffOn_iff_contDiffOn.2 (hg n).contDiffOn) hg'
  have hLimit := tendsto_compact_halfPlane_area_of_eventual_embedded_C1
    form he he' hw hv hval hder hK hKS
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have ht : Tendsto (fun n ↦ ε n * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using hε₀.mul_const R
  apply hLimit.congr'
  filter_upwards [ht.eventually_lt_const zero_lt_one] with n hn
  have hAE := boundaryAffine_areaDensity_ae (chordFlowStraightenedStrip hω (u n))
    (fun _ _ ↦ rfl) upper s (hε n) hn
  rw [chordFlowStraightenedStrip_complexDensity hω (u n)] at hAE
  have hAE' := ae_mono (Measure.restrict_mono
    (show K ⊆ HP ∩ closedBall 0 R from fun z hz ↦ ⟨hKS hz,hR hz⟩) le_rfl) hAE
  exact (integral_congr_ae hAE').trans
    (integral_boundaryAffine_density upper s (hε n) hK.measurableSet (u n)).symm

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.discCoreMassTendsto_of_straightenedJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.discCoreMassTendsto_of_straightenedJets

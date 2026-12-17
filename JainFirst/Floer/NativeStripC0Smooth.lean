module

public import JainFirst.ChordFlowConcentrationDensity
public import JainFirst.Floer.NativeStripC0Gradient
public import JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous
public import JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceFlow
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.StripBubble2Native
import all JainFirst.StripBubble2Higher
import all JainFirst.StripCompactnessRescaling
import TauCeti.Analysis.Complex.ReImTopology

/-!
# All physical strip jets from value convergence

For a fixed native Hamiltonian datum on a compact symplectic manifold,
closed-strip value convergence implies convergence of every spatial chart
derivative on the same sequence. The two boundary supports are the ranges
of actual compact smooth Lagrangian embeddings. The ambient metric is
realized by an isometric smooth immersion into a finite-dimensional normed
space.

The actual reverse Hamiltonian flow gives a homogeneous equation and
preserves value convergence. Native C0 compactness then bounds its first
derivatives, the closed-edge elliptic bootstrap bounds all derivatives,
and the forward Hamiltonian flow returns the original physical maps. No
energy budget, gradient premise or additional subsequence is used.

The final theorem uses the original real strip coordinates and includes
both boundary lines. Its windows must lie in the chosen target chart for
the limit map. This result proves convergence of supplied native strips;
it does not construct gluing recoveries, a selected limit, or collars.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open JainFirst.StripCompactness JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output input' output' : HamiltonianChord D L₀ L₁}

/-- The actual reverse Hamiltonian time map preserves locally uniform
convergence on the entire original closed strip. The limit may have
different full asymptotic chords from the sequence. -/
theorem nativeStrip_straightened_convergence_of_locallyUniformly
    (hω : form.IsSymplectic)
    (u : ℕ → Strip D input output) (v : Strip D input' output')
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      v.complexMap atTop complexStrip) :
    TendstoLocallyUniformlyOn
      (fun n ↦ (chordFlowStraightenedStrip hω (u n)).complexMap)
      (chordFlowStraightenedStrip hω v).complexMap atTop complexStrip := by
  let F (q : ℝ × M) := chordFlow D q.1 0 q.2
  have hFsm : ContMDiff ((𝓘(ℝ)).prod I) I ∞ F :=
    (chordFlow_contMDiff D hω.isNondegenerate).comp
      ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  have hF : Continuous F := hFsm.continuous
  have hTime (z : ℂ) : Tendsto (fun q : ℕ × ℂ ↦ q.2.im)
      (atTop ×ˢ 𝓝[complexStrip] z) (𝓝 z.im) :=
    continuous_im.continuousWithinAt.tendsto.comp tendsto_snd
  have hPhysical (z : ℂ) (hz : z ∈ complexStrip) :
      Tendsto (fun q : ℕ × ℂ ↦ (u q.1).complexMap q.2)
        (atTop ×ˢ 𝓝[complexStrip] z) (𝓝 (v.complexMap z)) :=
    HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hz hval
      (v.complexMap_smooth.continuousOn z hz)
  have hTransformed : TendstoLocallyUniformlyOn
      (fun n z ↦ F (z.im, (u n).complexMap z))
      (fun z ↦ F (z.im, v.complexMap z)) atTop complexStrip := by
    apply tendstoLocallyUniformlyOn_iff_forall_tendsto.2
    intro z hz
    have hSource := (hF.tendsto (z.im, v.complexMap z)).comp
      ((hTime z).prodMk_nhds (hPhysical z hz))
    have hLimit := (hF.tendsto (z.im, v.complexMap z)).comp
      ((hTime z).prodMk_nhds
        ((v.complexMap_smooth.continuousOn z hz).tendsto.comp tendsto_snd))
    exact (hLimit.prodMk_nhds hSource).mono_right (nhds_le_uniformity _)
  have hReadback {i o : HamiltonianChord D L₀ L₁}
      (w : Strip D i o) (z : ℂ) (hz : z ∈ complexStrip) :
      F (z.im, w.complexMap z) =
        (chordFlowStraightenedStrip hω w).complexMap z := by
    have h := congrArg (chordFlow D z.im 0)
      (chordFlowStraightenedStrip_complexMap_recover hω w hz)
    rw [chordFlow_trans D hω.isNondegenerate, chordFlow_self] at h
    exact h.symm
  exact (hTransformed.congr (fun n z hz ↦ hReadback (u n) z hz)).congr_right
    (fun z hz ↦ hReadback v z hz)

private theorem nativeC0Smooth_strip_thick :
    complexStrip ⊆ closure (interior complexStrip) := by
  let Ω : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage continuous_im
  have hΩS : Ω ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hClosure : closure Ω = complexStrip := by
    rw [show Ω = Complex.im ⁻¹' Ioo (0 : ℝ) 1 from rfl,
      Complex.closure_preimage_im, closure_Ioo zero_ne_one]
    rfl
  calc
    complexStrip = closure Ω := hClosure.symm
    _ ⊆ closure (interior complexStrip) := closure_mono (interior_maximal hΩS hΩ)

variable {W F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

/-- Closed-strip value convergence of the original fixed-equation native
strips implies convergence of every physical complex-coordinate chart
jet. The gradient bound is derived, including at both boundary edges. -/
theorem nativeStrip_smooth_complex_convergence_of_locallyUniformly
    (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) (v₀ : Strip D input' output')
    (hPhysical : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      v₀.complexMap atTop complexStrip) :
    ∀ x : M, ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ (u n).complexMap) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I x ∘ v₀.complexMap) complexStrip)
      atTop (complexStrip ∩ v₀.complexMap ⁻¹' (extChartAt I x).source) := by
  let w (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  let v := chordFlowStraightenedStrip hω v₀
  have hval : TendstoLocallyUniformlyOn (fun n ↦ (w n).complexMap) v.complexMap
      atTop complexStrip := nativeStrip_straightened_convergence_of_locallyUniformly
        hω u v₀ hPhysical
  have hMoved : chordFlow D 0 1 ⁻¹' L₁ = range (chordFlow D 1 0 ∘ j₁) := by
    rw [chordFlowReverse_range D hω, ← hL₁]
  have hjMoved := chordFlowReverse_lagrangianEmbedding D hω hj₁ 1
  have hgrad := nativeStrip_compact_gradient_bound_of_locallyUniformly
    hω he he' hj₀ hjMoved hL₀ hMoved w (fun _ _ ↦ rfl)
    v.complexMap v.complexMap_smooth.continuousOn hval
  have hbd := trineProfile_homogeneous_original_local_jets he he' hω.isNondegenerate
    hj₀ hjMoved hL₀ hMoved w (fun _ _ ↦ rfl) v hval hgrad
  let F (q : ℝ × M) : M := chordFlow D 0 q.1 q.2
  have hF : ContMDiff ((𝓘(ℝ)).prod I) I ∞ F :=
    (chordFlow_contMDiff D hω.isNondegenerate).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hJoint (z : ℂ) (hz : z ∈ complexStrip) :
      Tendsto (fun q : ℕ × ℂ ↦ (w q.1).complexMap q.2)
        (atTop ×ˢ 𝓝[complexStrip] z) (𝓝 (v.complexMap z)) :=
    HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hz hval
      (v.complexMap_smooth.continuousOn z hz)
  have hSource (n : ℕ) : EqOn (fun z : ℂ ↦ F (z.im, (w n).complexMap z))
      (u n).complexMap complexStrip := fun _ hz ↦
    chordFlowStraightenedStrip_complexMap_recover hω (u n) hz
  have hLimit : EqOn (fun z : ℂ ↦ F (z.im, v.complexMap z))
      v₀.complexMap complexStrip := fun _ hz ↦
    chordFlowStraightenedStrip_complexMap_recover hω v₀ hz
  intro x k
  have hη : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) (extChartAt I x).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := x))
  have hJets := trineProfile_tendstoLocallyUniformlyOn_jets_fixedTimeMap
    isClosed_complexStrip
    ((convex_halfSpace_im_ge (0 : ℝ)).inter (convex_halfSpace_im_le (1 : ℝ)))
    uniqueDiffOn_strip nativeC0Smooth_strip_thick Complex.im Complex.imCLM.contDiff F hF
    v.complexMap_smooth hJoint
    (fun z _ ↦ ⟨1, zero_lt_one, Eventually.of_forall fun n ↦
      (w n).complexMap_smooth.mono inter_subset_left⟩)
    hbd (isOpen_extChartAt_source x) hη k
  have hSet : (complexStrip ∩ (fun z : ℂ ↦ F (z.im, v.complexMap z)) ⁻¹'
      (extChartAt I x).source) = complexStrip ∩ v₀.complexMap ⁻¹'
        (extChartAt I x).source := by
    ext z
    by_cases hz : z ∈ complexStrip
    · simp only [mem_inter_iff, mem_preimage, hz, true_and, hLimit hz]
    · simp only [mem_inter_iff, hz, false_and]
  rw [hSet] at hJets
  refine (hJets.congr (fun n z hz ↦ ?_)).congr_right (fun z hz ↦ ?_)
  · exact iteratedFDerivWithin_congr
      (fun w hw ↦ congrArg (extChartAt I x) (hSource n hw)) hz.1 k
  · exact iteratedFDerivWithin_congr
      (fun w hw ↦ congrArg (extChartAt I x) (hLimit hw)) hz.1 k

private theorem nativeC0Smooth_uniform_jets_comp_equiv
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] F) {K : Set E} {T : Set F} {f : ℕ → F → G} {g : F → G}
    (hT : UniqueDiffOn ℝ T) (hK : K ⊆ e ⁻¹' T) (k : ℕ)
    (h : TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n) T)
      (iteratedFDerivWithin ℝ k g T) atTop (e '' K)) :
    TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n ∘ e) (e ⁻¹' T))
      (iteratedFDerivWithin ℝ k (g ∘ e) (e ⁻¹' T)) atTop K := by
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := G)
    (fun _ : Fin k ↦ e.toContinuousLinearMap)
  have hp := (h.comp e).mono (show K ⊆ e ⁻¹' (e '' K) from subset_preimage_image _ _)
  have hA := A.uniformContinuous.comp_tendstoUniformlyOn hp
  refine (hA.congr (.of_forall fun n z hz ↦ ?_)).congr_right (fun z hz ↦ ?_)
  · exact (e.iteratedFDerivWithin_comp_right (f n) hT (hK hz) k).symm
  · exact (e.iteratedFDerivWithin_comp_right g hT (hK hz) k).symm

/-- Value convergence in the original real strip coordinates implies
uniform convergence of all physical chart jets on compact closed-strip
chart windows. The full sequence and its fixed native Hamiltonian datum
are retained; the two boundary lines are included. -/
theorem nativeStrip_smooth_convergence_of_locallyUniformly
    (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) (v : Strip D input' output')
    (hPhysical : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map)
      (stripMap v.map) atTop closedStrip) :
    ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ closedStrip ∩ (stripMap v.map) ⁻¹' (extChartAt I x).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ stripMap (u n).map) closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I x ∘ stripMap v.map) closedStrip)
        atTop K := by
  let a := Complex.equivRealProdCLM.symm
  have hPre : a ⁻¹' complexStrip = closedStrip := by
    ext z
    simp only [mem_preimage, complexStrip, mem_ofPred_eq, closedStrip, a,
      Complex.equivRealProdCLM_symm_apply_im]
  have hMaps : MapsTo a closedStrip complexStrip := by
    intro z hz
    have h : z ∈ a ⁻¹' complexStrip := hPre.symm ▸ hz
    exact h
  have hMap (n : ℕ) : (u n).complexMap ∘ a = stripMap (u n).map := by
    funext z
    simp only [Strip.complexMap, Function.comp_def, a,
      ContinuousLinearEquiv.apply_symm_apply]
  have hLim : v.complexMap ∘ a = stripMap v.map := by
    funext z
    simp only [Strip.complexMap, Function.comp_def, a,
      ContinuousLinearEquiv.apply_symm_apply]
  have hComplex : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      v.complexMap atTop complexStrip :=
    hPhysical.comp Complex.equivRealProdCLM (fun _ hz ↦ hz)
      Complex.equivRealProdCLM.continuous.continuousOn
  intro x K hK hSub k
  have hComplexK : a '' K ⊆ complexStrip ∩ v.complexMap ⁻¹' (extChartAt I x).source := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨hMaps (hSub hy).1, ?_⟩
    change (v.complexMap ∘ a) y ∈ (extChartAt I x).source
    rw [hLim]
    exact (hSub hy).2
  have hJet := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (hK.image a.continuous)).1
      ((nativeStrip_smooth_complex_convergence_of_locallyUniformly
        hω he he' hj₀ hj₁ hL₀ hL₁ u v hComplex x k).mono hComplexK)
  have hReal := nativeC0Smooth_uniform_jets_comp_equiv a uniqueDiffOn_strip
    (fun _ hz ↦ hMaps (hSub hz).1) k hJet
  simpa only [hPre, Function.comp_assoc, hMap, hLim] using hReal

end JainFirst.Floer.V4

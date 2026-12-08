module

public import JainFirst.Unconditional.ContinuationBubbles.RescalingReadback
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeMass
public import JainFirst.StableExtractionAreaConvergence

/-! Canonical chart jets control the actual tangent density jointly as
the approximation index and a point of a compact footprint vary. This
includes real-edge derivatives of the limit half-plane. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "R2" => (ℝ × ℝ)

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W]

/-- A bundled derivative of a literal closed within-source map. -/
def footprintTangent (S : Set ℂ) (f : ℂ → M) (b : ℂ) (z : ℂ) : TangentBundle I M :=
  ⟨f z,mfderivWithin Ic I f S z b⟩

theorem footprintTangent_continuousOn {S : Set ℂ} (hS : UniqueDiffOn ℝ S)
    {f : ℂ → M} (hf : ContMDiffOn Ic I 1 f S) (b : ℂ) :
    ContinuousOn (footprintTangent (I := I) S f b) S := by
  have h : Continuous (fun z : ℂ ↦ (⟨z,b⟩ : TangentBundle Ic ℂ)) :=
    (tangentBundleModelSpaceHomeomorph Ic).symm.continuous.comp (continuous_id.prodMk continuous_const)
  exact (hf.continuousOn_tangentMapWithin le_rfl hS.uniqueMDiffOn).comp h.continuousOn
    (fun _ hz ↦ hz)

/-- Closed-source first-jet convergence evaluated by any continuous
intrinsic tangent density. The approximating maps need only be
differentiable on eventual local neighborhoods of each test point. -/
theorem footprint_density_locallyUniformlyOn_of_chart_jets
    {S : Set ℂ} (hS : UniqueDiffOn ℝ S)
    {w : ℕ → ℂ → M} {v : ℂ → M} (hv : ContMDiffOn Ic I 1 v S)
    (hw : ∀ x ∈ S, ∀ᶠ y : ℕ × ℂ in atTop ×ˢ 𝓝[S] x,
      MDifferentiableWithinAt Ic I (w y.1) S y.2)
    {e : M → W} (he : IsEmbedding e)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ e ∘ w n) (e ∘ v) atTop S)
    (hjet : ∀ p, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1 (extChartAt I p ∘ w n) S)
      (iteratedFDerivWithin ℝ 1 (extChartAt I p ∘ v) S)
      atTop (S ∩ v ⁻¹' (extChartAt I p).source))
    {Q : TangentBundle I M → ℝ} (hQ : Continuous Q) (b : ℂ) :
    TendstoLocallyUniformlyOn (fun n ↦ Q ∘ footprintTangent (I := I) S (w n) b)
      (Q ∘ footprintTangent (I := I) S v b) atTop S := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  let p := v x
  let T := trivializationAt E (TangentSpace I) p
  let χ := extChartAt I p
  let U := S ∩ v ⁻¹' χ.source
  have hxT : v x ∈ T.baseSet := mem_chart_source H p
  have hxχ : v x ∈ χ.source := mem_extChartAt_source p
  have hxU : x ∈ U := ⟨hx,hxχ⟩
  have hU : 𝓝[U] x = 𝓝[S] x :=
    nhdsWithin_inter_of_mem' ((hv.continuousOn x hx).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source p).mem_nhds hxχ))
  have hvals : Tendsto (fun y : ℕ × ℂ ↦ w y.1 y.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 (v x)) :=
    he.isInducing.tendsto_nhds_iff.2
      (HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx hval
        (he.continuous.comp_continuousOn hv.continuousOn x hx))
  have hdiff (z : ℂ) (hz : z ∈ U) :
      ContDiffWithinAt ℝ 1 (χ ∘ v) S z := by
    have hχ := (contMDiffOn_extChartAt (I := I) (x := p) (n := 1))
    have hd := (hχ.comp (hv.mono inter_subset_left)
      (fun z (hz : z ∈ U) ↦ by simpa only [χ,extChartAt_source] using hz.2)) z hz
    have hnear : U ∈ 𝓝[S] z := inter_mem self_mem_nhdsWithin
      ((hv.continuousOn z hz.1).preimage_mem_nhdsWithin
        ((isOpen_extChartAt_source p).mem_nhds hz.2))
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 hd).mono_of_mem_nhdsWithin hnear
  have hderCont : ContinuousOn (fderivWithin ℝ (χ ∘ v) S) U :=
    fun z hz ↦ ((hdiff z hz).continuousWithinAt_fderivWithin hS one_ne_zero hz.1).mono inter_subset_left
  have hder := HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
    (D := S) (U := U) (fun z hz ↦ hS z hz.1) (hjet p)
  have hders := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    hxU hder (hderCont x hxU)
  rw [hU] at hders
  have hread (f : ℂ → M) (z : ℂ) (hz : z ∈ S)
      (hf : MDifferentiableWithinAt Ic I f S z) (hfT : f z ∈ T.baseSet) :
      (T (footprintTangent (I := I) S f b z)).2 = fderivWithin ℝ (χ ∘ f) S z b := by
    unfold footprintTangent
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ T hfT,
      TangentBundle.continuousLinearMapAt_trivializationAt hfT]
    have hc := mfderivWithin_comp (u := univ) z
      (mdifferentiableAt_extChartAt hfT).mdifferentiableWithinAt hf
      (mapsTo_univ _ _) (hS z hz).uniqueMDiffWithinAt
    rw [mfderivWithin_univ,mfderivWithin_eq_fderivWithin] at hc
    exact (DFunLike.congr_fun hc b).symm
  have hT : Tendsto (fun y : ℕ × ℂ ↦ footprintTangent (I := I) S (w y.1) b y.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 (footprintTangent (I := I) S v b x)) := by
    apply (T.tendsto_nhds_iff (T.mem_source.2 hxT)).2
    refine ⟨hvals,?_⟩
    rw [hread v x hx ((hv x hx).mdifferentiableWithinAt one_ne_zero) hxT]
    refine (((ContinuousLinearMap.apply ℝ E b).continuous.tendsto _).comp hders).congr' ?_
    filter_upwards [hw x hx,hvals.eventually (T.open_baseSet.mem_nhds hxT),
      tendsto_snd.eventually (self_mem_nhdsWithin (s := S) (a := x))] with y hy hyT hyS
    exact (hread (w y.1) y.2 hyS hy hyT).symm
  have hv' : Tendsto (fun y : ℕ × ℂ ↦ footprintTangent (I := I) S v b y.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 (footprintTangent (I := I) S v b x)) :=
    Tendsto.comp ((footprintTangent_continuousOn hS hv b) x hx) tendsto_snd
  exact (((hQ.tendsto _).comp hv').prodMk_nhds ((hQ.tendsto _).comp hT)).mono_right
    (nhds_le_uniformity (Q (footprintTangent (I := I) S v b x)))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.footprint_density_locallyUniformlyOn_of_chart_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.footprint_density_locallyUniformlyOn_of_chart_jets

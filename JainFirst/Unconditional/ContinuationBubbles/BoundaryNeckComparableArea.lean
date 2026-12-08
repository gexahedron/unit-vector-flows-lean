module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableJets
public import JainFirst.StableExtraction2Area
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShell
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNativeReadoutMass
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Local (C^1) convergence of the comparable half-plane retains
the actual area of a compact charge separated from the collapsed points.
A global bound on the true truncated prelimit area gives finite limiting
area by Fatou, without integrating any artificial outward extension. -/

@[expose] public noncomputable section

open Complex ENNReal Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7800000

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

theorem boundary_comparable_density_converges
    {e : M → W} (he : IsEmbedding e) (hei : IsImmersion I 𝓘(ℝ,W) ∞ e)
    {U : Set ℂ} (hU : IsOpen U) {u : ℕ → ℂ → M} {v : ℂ → M}
    (hv : ContMDiffOn IC I ∞ v (HP ∩ U))
    (hVal : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop (HP ∩ U))
    (hDer : TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (e ∘ u n) HP)
      (fderivWithin ℝ (e ∘ v) HP) atTop (HP ∩ U))
    (hLocal : ∀ x ∈ HP ∩ U, ∃ O : Set ℂ, IsOpen O ∧ x ∈ O ∧
      ∀ᶠ n in atTop, ContMDiffOn IC I 1 (u n) (HP ∩ O)) :
    TendstoLocallyUniformlyOn (fun n ↦ boundaryAreaDensity form (u n) HP)
      (boundaryAreaDensity form v HP) atTop (HP ∩ U) := by
  let S := HP ∩ U
  have hUni : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hVd (x : ℂ) (hx : x ∈ S) : MDifferentiableWithinAt IC I v HP x :=
    ((hv x hx).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU.mem_nhds hx.2)))).mdifferentiableWithinAt (by simp)
  have hVS : UniqueDiffOn ℝ S := hUni.inter hU
  have hD : ContinuousOn (boundaryAreaDensity form v HP) S := by
    refine (StableExtraction.continuousOn_boundaryAreaDensity form hVS
      (hv.of_le (by simp))).congr ?_
    intro x hx
    simp only [S,boundaryAreaDensity,mfderivWithin_inter (hU.mem_nhds hx.2)]
  have hE : ContDiffOn ℝ 1 (e ∘ v) S :=
    contMDiffOn_iff_contDiffOn.1 ((hei.contMDiff.of_le (by simp)).comp_contMDiffOn (hv.of_le (by simp)))
  have hE' : ContinuousOn (fderivWithin ℝ (e ∘ v) HP) S :=
    (hE.continuousOn_fderivWithin hVS le_rfl).congr
      (fun x hx ↦ (fderivWithin_inter (hU.mem_nhds hx.2)).symm)
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have hva := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx hVal (hE.continuousOn x hx)
  have hda := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx hDer (hE' x hx)
  have hh : Tendsto (fun q : ℕ × ℂ ↦ boundaryAreaDensity form (u q.1) HP q.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 (boundaryAreaDensity form v HP x)) := by
    apply StableExtraction.tendsto_areaDensity_of_embedded_derivatives form he hei _
      (hUni x hx.1) (hVd x hx) hva hda
    obtain ⟨O,hO,hxO,hC⟩ := hLocal x hx
    filter_upwards [tendsto_fst.eventually hC,
      tendsto_snd.eventually (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO.mem_nhds hxO))
        : S ∩ O ∈ 𝓝[S] x)] with q hq hqo
    have hqo' : q.2 ∈ HP ∩ O := ⟨hqo.1.1,hqo.2⟩
    exact ⟨hUni _ hqo'.1,((hq _ hqo').mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO.mem_nhds hqo'.2)))).mdifferentiableWithinAt (by simp)⟩
  have hvLim : Tendsto (fun q : ℕ × ℂ ↦ boundaryAreaDensity form v HP q.2)
      (atTop ×ˢ 𝓝[S] x) (𝓝 (boundaryAreaDensity form v HP x)) :=
    Filter.Tendsto.comp (hD x hx) tendsto_snd
  exact (hvLim.prodMk_nhds hh).mono_right (nhds_le_uniformity _)

omit [I.Boundaryless] in
theorem boundary_comparable_finite_area_of_budget
    (hJ : form.Tames J) {Z : Set ℂ} (hZ : Z.Finite) {u : ℕ → ℂ → M} {v : ℂ → M}
    (hv : ContMDiffOn IC I ∞ v (HP \ Z))
    (hCR : ∀ z ∈ HP \ Z, mfderivWithin IC I v HP z Complex.I =
      J (v z) (mfderivWithin IC I v HP z (1 : ℂ)))
    (hDensity : TendstoLocallyUniformlyOn (fun n ↦ boundaryAreaDensity form (u n) HP)
      (boundaryAreaDensity form v HP) atTop (HP \ Z))
    {a : ℕ → ℂ → ℝ} {B : ℝ}
    (ha : ∀ n, IntegrableOn (a n) HP)
    (ha₀ : ∀ n, 0 ≤ᵐ[volume.restrict HP] a n)
    (hB : ∀ᶠ n in atTop, (∫ z in HP,a n z) ≤ B)
    (hRead : ∀ z ∈ HP \ Z, ∀ᶠ n in atTop, a n z = boundaryAreaDensity form (u n) HP z) :
    IntegrableOn (boundaryAreaDensity form v HP) HP ∧
      (∫ z in HP,boundaryAreaDensity form v HP z) ≤ B := by
  let b := boundaryAreaDensity form v HP
  let S := HP \ Z
  have hHP : MeasurableSet HP := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have hS : MeasurableSet S := hHP.diff hZ.isClosed.measurableSet
  have hAvoid : ∀ᵐ z : ℂ ∂volume, z ∉ Z := measure_eq_zero_iff_ae_notMem.1 (hZ.measure_zero volume)
  have hAE : ∀ᵐ z ∂volume.restrict HP, z ∈ S := by
    filter_upwards [ae_restrict_mem hHP,ae_restrict_of_ae hAvoid] with z hz hz'
    exact ⟨hz,hz'⟩
  have hCont : ContinuousOn b S := by
    have hU := hZ.isClosed.isOpen_compl
    have hD : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hU
    refine (StableExtraction.continuousOn_boundaryAreaDensity form hD (hv.of_le (by simp))).congr ?_
    intro z hz
    simp only [b,boundaryAreaDensity,S,Set.sdiff_eq,mfderivWithin_inter (hU.mem_nhds hz.2)]
  have hb : AEStronglyMeasurable b (volume.restrict HP) := by
    have hMeas : volume.restrict HP ≤ volume.restrict S :=
      Measure.restrict_mono_ae ((ae_restrict_iff' hHP).1 hAE)
    exact (hCont.aestronglyMeasurable hS).mono_measure hMeas
  have hb₀ : 0 ≤ᵐ[volume.restrict HP] b :=
    hAE.mono (fun z hz ↦ boundary_neck_area_nonneg hJ (hCR z hz))
  let f (n : ℕ) (z : ℂ) := ENNReal.ofReal (a n z)
  have hMeas (n : ℕ) : AEMeasurable (f n) (volume.restrict HP) :=
    (ha n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hLim : ∀ᵐ z ∂volume.restrict HP, Tendsto (fun n ↦ f n z) atTop (𝓝 (ENNReal.ofReal (b z))) := by
    filter_upwards [hAE] with z hz
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hDensity.tendsto_at hz).congr' (Filter.EventuallyEq.symm (hRead z hz)))
  have hB' : ∀ᶠ n in atTop, ∫⁻ z in HP,f n z ≤ ENNReal.ofReal B := by
    filter_upwards [hB] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal (ha n) (ha₀ n)]
    exact ENNReal.ofReal_le_ofReal hn
  have hMass : (∫⁻ z in HP,ENNReal.ofReal (b z)) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ z in HP,liminf (fun n ↦ f n z) atTop :=
        lintegral_congr_ae (hLim.mono fun _ hz ↦ hz.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ z in HP,f n z) atTop := lintegral_liminf_le' hMeas
      _ ≤ _ := liminf_le_of_le (isBoundedUnder_of ⟨0,fun _ ↦ bot_le⟩) fun c hc ↦ by
        obtain ⟨n,hn,hn'⟩ := (hB'.and hc).exists
        exact hn'.trans hn
  have hI : IntegrableOn b HP := (lintegral_ofReal_ne_top_iff_integrable hb hb₀).1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMass)
  have hB₀ : 0 ≤ B := by
    obtain ⟨n,hn⟩ := hB.exists
    exact (integral_nonneg_of_ae (ha₀ n)).trans hn
  refine ⟨hI,?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
  rwa [← ofReal_integral_eq_lintegral_ofReal hI hb₀,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hb₀),ENNReal.toReal_ofReal hB₀] at h

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundary_comparable_finite_area_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundary_comparable_finite_area_of_budget

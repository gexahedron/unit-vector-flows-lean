module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNativeReadoutMass
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNativeReadoutGeometry
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryDiscFinish
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeSphere
public import JainFirst.StripBubble3Tangent
public import JainFirst.StripBubble4Regularity
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryEnergy
import all JainFirst.StableExtraction3PlaneRescaling
import all JainFirst.StripCompactnessRescaling
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Physical finite energy of an actual signed shifted half-plane. The
retained datum is required only on the exact window; original shifted
level maps need not be global solutions of that datum. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option synthInstance.maxHeartbeats 650000

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

local notation "R2" => (ℝ × ℝ)
local notation "Ir" => 𝓘(ℝ,R2)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "Ig" => (ModelWithCorners.prod 𝓘(ℝ,R2) I)
local notation "L" => Complex.equivRealProdCLM
local notation "TG" => TangentBundle Ig (R2 × M)
local notation "HP" => boundaryHalfPlane

/-- The actual normalized boundary rescaling has the stated original edge,
the same physical confinement, a nonconstant graph, and physical area
bounded by the local original continuation energy. No graph-dominance
constant enters the bound. -/
theorem native_boundary_local_graph_readout
    (hf : form.IsNondegenerate) (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e : R2 × M → Y} (he : IsEmbedding e)
    (u : ℕ → R2 → M) (hSmooth : ∀ n, ContMDiffOn Ir I ∞ (u n) closedStrip) (top : Bool)
    {K : Set M} (hK : IsCompact K) (hConf : ∀ n, MapsTo (u n) closedStrip K)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ} (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    {b : ℝ} (hb : 0 ≤ b)
    (hGap : Tendsto (fun n ↦ (if top then 1-(c n).im else (c n).im) / ε n) atTop (𝓝 b))
    (hEq : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1, LocalContinuationEquation D (u n) (L z))
    {Γ : ℂ → R2 × M} (hΓ : ContMDiffOn Ic Ig ∞ Γ HP)
    (hCR : ∀ z ∈ HP, mfderivWithin Ic Ig Γ HP z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
        (Γ z) (mfderivWithin Ic Ig Γ HP z (1 : ℂ)))
    (hNorm : ‖fderivWithin ℝ (e ∘ Γ) HP ((b : ℂ) * Complex.I)‖ = 1)
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ (G.symm ∘ fixedPhysicalGraph (u n) ∘ L) ∘
        boundaryAffine top (c n).re (ε n)) (e ∘ Γ) atTop HP)
    (hJets : ∀ a, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1
        (extChartAt Ig a ∘ (G.symm ∘ fixedPhysicalGraph (u n) ∘ L) ∘
          boundaryAffine top (c n).re (ε n)) HP)
      (iteratedFDerivWithin ℝ 1 (extChartAt Ig a ∘ Γ) HP) atTop
      (HP ∩ Γ ⁻¹' (extChartAt Ig a).source))
    (dens : ℕ → ℂ → ℝ) (hInt : ∀ n, Integrable (dens n)) (hNonneg : ∀ n z, 0 ≤ dens n z)
    (hDensity : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1,
      dens n z = localContinuationDensity D (u n) (L z))
    {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 z₀)
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ q in U, dens n q) ≤ A) :
    let v := fun z ↦ (G (Γ z)).2
    (L z₀).2 = (if top then 1 else 0) ∧ (∀ z ∈ HP, (G (Γ z)).1 = L z₀) ∧
    MapsTo v HP K ∧ (∃ x ∈ HP, ∃ y ∈ HP, Γ x ≠ Γ y) ∧
    IntegrableOn (boundaryAreaDensity form v HP) HP ∧
    (∫ z in HP, boundaryAreaDensity form v HP z) ≤ A := by
  obtain ⟨hEdge,hAffine⟩ := boundaryAffine_original_attaching_point top hc hε hε₀ hGap
  let a (n : ℕ) := boundaryAffine top (c n).re (ε n)
  let W (n : ℕ) := (G.symm ∘ fixedPhysicalGraph (u n) ∘ L) ∘ a n
  let w := G ∘ Γ
  let v := Prod.snd ∘ w
  have hExact (n : ℕ) : G ∘ W n = fixedPhysicalGraph (u n) ∘ L ∘ a n := by
    funext z
    exact G.apply_symm_apply _
  have hV (z : ℂ) (hz : z ∈ HP) : Tendsto (fun n ↦ W n z) atTop (𝓝 (Γ z)) :=
    he.isInducing.tendsto_nhds_iff.2 (hVal.tendsto_at hz)
  have hF (z : ℂ) (hz : z ∈ HP) :
      Tendsto (fun n ↦ (G (W n z)).1) atTop (𝓝 (G (Γ z)).1) :=
    ((continuous_fst.comp G.contMDiff.continuous).tendsto _).comp (hV z hz)
  have hBase (z : ℂ) (hz : z ∈ HP) : (G (Γ z)).1 = L z₀ := by
    have hFA : Tendsto (fun n ↦ L (a n z)) atTop (𝓝 (L z₀)) :=
      (Complex.equivRealProdCLM.continuous.tendsto _).comp (hAffine z)
    have hActual (n : ℕ) : (G (W n z)).1 = L (a n z) :=
      congrArg Prod.fst (congrFun (hExact n) z)
    exact tendsto_nhds_unique (hF z hz) (hFA.congr' (Eventually.of_forall fun n ↦ (hActual n).symm))
  have hKeep : MapsTo v HP K := by
    intro z hz
    have hSmall : ∀ᶠ n in atTop, ε n * ‖z‖ ≤ 1 := by
      have h : Tendsto (fun n ↦ ε n * ‖z‖) atTop (𝓝 0) := by
        simpa only [zero_mul] using hε₀.mul_const ‖z‖
      exact (h.eventually (Iio_mem_nhds (zero_lt_one' ℝ))).mono fun _ hh ↦ hh.le
    have ht := ((continuous_snd.comp G.contMDiff.continuous).tendsto _).comp (hV z hz)
    apply hK.isClosed.mem_of_tendsto ht
    filter_upwards [hSmall] with n hn
    have hStrip : a n z ∈ complexStrip := boundaryAffine_mem_strip top (c n).re (hε n).le
      hn ⟨hz,mem_closedBall_zero_iff.2 le_rfl⟩
    have hS' : L (a n z) ∈ closedStrip := by
      change (a n z).im ∈ Icc (0 : ℝ) 1
      simpa only [complexStrip,mem_ofPred_eq] using hStrip
    have hValn := hConf n hS'
    have hExact2 : (G (W n z)).2 = u n (L (a n z)) :=
      congrArg Prod.snd (congrFun (hExact n) z)
    change (G (W n z)).2 ∈ K
    exact hExact2.symm ▸ hValn
  have hS : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hMd : UniqueMDiffOn Ic HP := hS.uniqueMDiffOn
  obtain ⟨hv,hFrozen⟩ := frozen_physical_equation_of_graph G hf D hMd hΓ hBase hCR
  have hq : (b : ℂ) * Complex.I ∈ HP := by simp [boundaryHalfPlane,hb]
  have hNC := nonconstant_halfPlane_of_normalized_embedded_derivative hq hNorm
  let cs (n : ℕ) : ℂ := ((c n).re : ℂ) + if top then Complex.I else 0
  let δ (n : ℕ) : ℝ := if top then -ε n else ε n
  have hAeq (n : ℕ) : a n = StableExtraction.planeRescale (cs n) (δ n) :=
    boundaryAffine_eq_signed_planeRescale top (c n).re (ε n)
  have hδ (n : ℕ) : δ n ≠ 0 := by
    cases top <;> simp [δ,(hε n).ne']
  have hMeasHP : MeasurableSet HP := (isClosed_le continuous_const continuous_im).measurableSet
  have hAE : ∀ᵐ z ∂volume.restrict HP, 0 < z.im := by
    have h0 : ∀ᵐ z : ℂ, z.im ≠ 0 := by
      rw [ae_iff]
      simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
    filter_upwards [ae_restrict_mem hMeasHP,ae_restrict_of_ae h0] with z hz hn
    exact lt_of_le_of_ne hz hn.symm
  have hNear' : ∀ᵐ z ∂volume.restrict HP, ∀ᶠ n in atTop,
      StableExtraction.planeRescale (cs n) (δ n) z ∈ U := by
    apply Filter.Eventually.of_forall
    intro z
    exact ((hAffine z).congr' (Eventually.of_forall fun n ↦ congrFun (hAeq n) z)).eventually hNear
  have hAreaPos (z : ℂ) (hz : z ∈ HP) : 0 ≤ boundaryAreaDensity form v HP z := by
    change 0 ≤ form.eval₂ (v z) (mfderivWithin Ic I v HP z (1 : ℂ)) (mfderivWithin Ic I v HP z Complex.I)
    have hh := hFrozen z hz
    change mfderivWithin Ic I v HP z Complex.I =
      (D.complexStructure.freezeSmooth (L z₀)) (v z) (mfderivWithin Ic I v HP z (1 : ℂ)) at hh
    rw [hh]
    by_cases h0 : mfderivWithin Ic I v HP z (1 : ℂ) = 0
    · rw [h0,SmoothBundleForm.eval₂_zero_left]
    · exact ((SmoothTwoForm.tames_iff.1 (continuation_frozen_tame D (L z₀))) _ _ h0).le
  have hMeas : AEStronglyMeasurable (boundaryAreaDensity form v HP) (volume.restrict HP) :=
    (CrossBlock.continuousOn_boundaryAreaDensity_of_contMDiffOn hS
      (hv.of_le (by simp)) form).aestronglyMeasurable hMeasHP
  have hvD (n : ℕ) (z : ℂ) (hz : z ∈ OpenC) : MDifferentiableAt Ir I (u n) (L z) :=
    (((hSmooth n).mono (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)
  have hLim : ∀ᵐ z ∂volume.restrict HP,
      Tendsto (fun n ↦ δ n ^ 2 * dens n
        (StableExtraction.planeRescale (cs n) (δ n) z)) atTop
        (𝓝 (boundaryAreaDensity form v HP z)) := by
    filter_upwards [hAE] with z hz
    have hmem : z ∈ HP := hz.le
    have hnh : HP ∈ 𝓝 z :=
      mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hz) (fun _ ha ↦ ha.le)
    have hOpen : ∀ᶠ n in atTop, a n z ∈ OpenC ∩ ball z₀ 1 := by
      filter_upwards [boundaryAffine_eventually_interior top hε hε₀ hz,
        (hAffine z).eventually (ball_mem_nhds _ one_pos)] with n hn hn'
      exact ⟨hn,hn'⟩
    have hWD : ∀ᶠ n in atTop, MDifferentiableAt Ic Ig (W n) z := by
      filter_upwards [hOpen] with n hn
      have hd : MDifferentiableAt Ic Ig (fixedPhysicalGraph (u n) ∘ L) (a n z) :=
        (mdifferentiableAt_id.prodMk (hvD n _ hn.1)).comp _
          ((Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff Ic Ir ∞ L).mdifferentiableAt (by simp))
      have ha : MDifferentiableAt Ic Ic (a n) z :=
        ((hasDerivAt_boundaryAffine top (c n).re (ε n) z).differentiableAt.restrictScalars
          (𝕜 := ℝ)).mdifferentiableAt
      exact ((G.symm.contMDiff.mdifferentiableAt (by simp)).comp _ hd).comp z ha
    have hΓD : MDifferentiableAt Ic Ig Γ z := (hΓ.contMDiffAt hnh).mdifferentiableAt (by simp)
    have hJ := HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
      (D := HP) (U := HP ∩ Γ ⁻¹' (extChartAt Ig (Γ z)).source) (fun q hq ↦ hS q hq.1) (hJets (Γ z))
    have hd := hJ.tendsto_at (show z ∈ HP ∩ Γ ⁻¹' (extChartAt Ig (Γ z)).source
      from ⟨hmem,mem_extChartAt_source (Γ z)⟩)
    simp only [fderivWithin_of_mem_nhds hnh] at hd
    have hTan := tendsto_tangent_of_chart_derivatives hWD hΓD (hV z hmem) hd (1 : ℂ)
    have hP := interior_plane_tangent_push G hWD hΓD hTan
    have hT : Tendsto (fun n ↦
        let u' := fixedPhysicalGraph (u n) ∘ L ∘ StableExtraction.planeRescale (cs n) (δ n)
        (⟨u' z,mfderiv Ic Ig u' z (1 : ℂ)⟩ : TG)) atTop
        (𝓝 (⟨w z,mfderiv Ic Ig w z (1 : ℂ)⟩ : TG)) := by
      apply hP.congr'
      refine Eventually.of_forall fun n ↦ ?_
      change (⟨(G ∘ W n) z,mfderiv Ic Ig (G ∘ W n) z (1 : ℂ)⟩ : TG) = _
      rw [hExact,hAeq]
    have hE : Tendsto (fun n ↦ δ n ^ 2 * dens n (StableExtraction.planeRescale (cs n) (δ n) z))
        atTop (𝓝 (physicalGraphVerticalDensity D (⟨w z,mfderiv Ic Ig w z (1 : ℂ)⟩ : TG))) := by
      refine ((continuous_physicalGraphVerticalDensity D).continuousAt.tendsto.comp hT).congr' ?_
      filter_upwards [hOpen,hEq,hDensity] with n hn heq hds
      change (let g := (fixedPhysicalGraph (u n) ∘ L) ∘ StableExtraction.planeRescale (cs n) (δ n)
        physicalGraphVerticalDensity D (⟨g z,mfderiv Ic Ig g z (1 : ℂ)⟩ : TG)) = _
      rw [← hAeq n]
      have h₁ := physicalGraphVerticalDensity_planeRescale
        (c := cs n) (ε := δ n) (z := z) (hv := by rw [← hAeq n]; exact hvD n _ hn.1)
        (hEq := by rw [← hAeq n]; exact heq _ hn)
      rw [← hAeq n] at h₁
      exact h₁.trans (congrArg (fun x : ℝ ↦ δ n ^ 2 * x) (hds _ hn).symm)
    have hwD : MDifferentiableAt Ic Ig w z := (G.contMDiff.mdifferentiableAt (by simp)).comp z hΓD
    have hEq := hFrozen z hmem
    simp only [mfderivWithin_of_mem_nhds hnh] at hEq
    rw [physicalGraphVerticalDensity_frozen_area D hwD (hBase z hmem) hEq] at hE
    simpa only [boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_of_mem_nhds hnh] using hE
  obtain ⟨hArea,hBound⟩ := rescaled_signed_window_mass_le hInt hNonneg hU hMeasHP
    hδ hNear' hMeas ((ae_restrict_mem hMeasHP).mono hAreaPos) hLim hA
  exact ⟨hEdge,hBase,hKeep,hNC,hArea,hBound⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_boundary_local_graph_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_boundary_local_graph_readout

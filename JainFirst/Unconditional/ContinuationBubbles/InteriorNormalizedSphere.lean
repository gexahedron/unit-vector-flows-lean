module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeSphere
public import JainFirst.Unconditional.ContinuationBubbles.RescalingPlaneLimit
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! Native sphere extraction at the original normalized continuation
scales, including the whole-plane branch of a moving-edge concentration. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {E H M Y W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

omit [I.Boundaryless] in
/-- At each interior source point the pulled-back graph really solves the
homogeneous equation of its actual fixed smooth gauge. -/
theorem continuationGaugedComplexGraph_equation
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M)) (hω : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output) {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    let w := G.symm ∘ continuationPhysicalComplexGraph u
    mfderiv IC IG w z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hω D)
        (w z) (mfderiv IC IG w z (1 : ℂ)) := by
  let w := G.symm ∘ continuationPhysicalComplexGraph u
  have hO : IsOpen {x : ℂ | x.im ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_im
  have hS : {x : ℂ | x.im ∈ Ioo (0 : ℝ) 1} ⊆ complexStrip := fun _ h ↦ Ioo_subset_Icc_self h
  have hd := ((continuationPhysicalComplexGraph_smooth u).mono hS).contMDiffAt (hO.mem_nhds hz)
  have hw : MDifferentiableAt IC IG w z :=
    (G.symm.contMDiff.mdifferentiableAt (by simp)).comp _ (hd.mdifferentiableAt (by simp))
  have hG := mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) hw
  have hGid : G ∘ w = continuationPhysicalComplexGraph u := funext fun _ ↦ G.apply_symm_apply _
  rw [hGid] at hG
  have hInject : Injective (mfderiv IG IG G (w z)) := by
    rw [← G.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (G.mfderivToContinuousLinearEquiv (by simp) (w z)).injective
  change mfderiv IC IG w z Complex.I = SmoothAlmostComplexStructure.pullback G
    (continuationPhysicalGraphACS hω D) (w z) (mfderiv IC IG w z (1 : ℂ))
  apply hInject
  rw [SmoothAlmostComplexStructure.mfderiv_pullback_apply G,
    show G (w z) = continuationPhysicalComplexGraph u z from congrFun hGid z]
  exact (DFunLike.congr_fun hG Complex.I).symm.trans
    ((continuationPhysicalComplexGraph_equation hω u hz).trans
      (congrArg (continuationPhysicalGraphACS hω D (continuationPhysicalComplexGraph u z))
        (DFunLike.congr_fun hG (1 : ℂ))))

/-- One whole-plane branch of the actual normalized continuation sequence
extracts, on a single further subsequence, a genuine nonconstant sphere.
The exact moving gauge or identity gauge supplies its retained chart jets;
physical area and the sphere's attachment remain the original ones. -/
theorem exists_native_interior_sphere_of_normalized
    (hω : form.IsSymplectic) (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {i : M → Y} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,Y) ∞ i)
    {e : R2 × M → W} (he : IsEmbedding e) (he' : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {K : Set M} (hK : IsCompact K) (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {z₀ : ℂ} (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hR : Tendsto R atTop atTop) (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    (hScale : let g (n : ℕ) := e ∘ G.symm ∘ continuationPhysicalComplexGraph (u n)
      ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (g n) complexStrip (c n)‖ = 1 ∧
        ∀ z ∈ complexStrip, dist (c n) z ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (g n) complexStrip z‖ ≤ 2)
    {Q : Set R2} (hQ : MeasurableSet Q) (hNear : Q ∈ 𝓝 (L z₀))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ q in Q ∩ openStrip, continuationDensity D (u n).map q) ≤ A) :
    ∃ (σ : ℕ → ℕ) (Γ : ℂ → R2 × M) (s : HolomorphicSphere (D.complexStructure.freezeSmooth (L z₀))),
      StrictMono σ ∧ ContMDiff IC IG ∞ Γ ∧ ‖fderiv ℝ (e ∘ Γ) 0‖ = 1 ∧
      (∃ x y, s.val x ≠ s.val y) ∧ 0 < s.area form ∧ s.area form ≤ A ∧
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = (G (Γ z)).2) ∧
      Tendsto (fun z ↦ (G (Γ z)).2) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      (∀ x, s.val x ∈ K) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ G.symm ∘ continuationPhysicalComplexGraph (u (σ n)) ∘
        StableExtraction.planeRescale (c (σ n)) (ε (σ n))) (e ∘ Γ) atTop ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt IG p ∘ G.symm ∘ continuationPhysicalComplexGraph (u (σ n)) ∘
          StableExtraction.planeRescale (c (σ n)) (ε (σ n))))
        (iteratedFDeriv ℝ k (extChartAt IG p ∘ Γ)) atTop (Γ ⁻¹' (extChartAt IG p).source) := by
  let w (n : ℕ) := G.symm ∘ continuationPhysicalComplexGraph (u n)
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hω.2 D)
  let P := L '' closedBall z₀ 1
  let Kgraph := G.symm '' (P ×ˢ K)
  have hP : IsCompact P := (isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous
  have hKg : IsCompact Kgraph := (hP.prod hK).image G.symm.continuous
  have hw (n : ℕ) : ContMDiffOn IC IG ∞ (w n) complexStrip :=
    G.symm.contMDiff.comp_contMDiffOn (continuationPhysicalComplexGraph_smooth (u n))
  have hCR (n : ℕ) (z : ℂ) (hz : z.im ∈ Ioo (0 : ℝ) 1) :
      mfderiv IC IG (w n) z Complex.I = J (w n z) (mfderiv IC IG (w n) z (1 : ℂ)) :=
    continuationGaugedComplexGraph_equation G hω.2 (u n) hz
  have hConfG (n : ℕ) : MapsTo (w n) (complexStrip ∩ ball z₀ 1) Kgraph := by
    intro z hz
    have hzS : L z ∈ closedStrip := hz.1
    refine ⟨continuationPhysicalComplexGraph (u n) z, ?_, rfl⟩
    exact ⟨⟨z,ball_subset_closedBall hz.2,rfl⟩,hConf n hzS⟩
  obtain ⟨σ,Γ,hσ,hΓ,hΓCR,hNorm,hΓK,hValues,hT,hJets⟩ :=
    exists_smooth_plane_graph_limit_of_normalized he he' J
      (fun n ↦ (hw n).mono inter_subset_left) (fun n z hz ↦ hCR n z hz.1)
      hKg hConfG hc hb ht hε hε₀ hR hShrink hScale
  have hNC : ∃ x y, Γ x ≠ Γ y := by
    by_contra! h
    have hConst : e ∘ Γ = fun _ ↦ e (Γ 0) := funext fun x ↦ congrArg e (h x 0)
    rw [hConst,fderiv_const_apply,norm_zero] at hNorm
    exact zero_ne_one hNorm
  have hΓK' (z : ℂ) : (G (Γ z)).2 ∈ K := by
    obtain ⟨p,hp,hp'⟩ := hΓK z
    rw [← hp',G.apply_symm_apply]
    exact hp.2
  obtain ⟨s,hNonconstant,hPos,hBound,hEq,hLim,hKall⟩ :=
    exists_native_interior_sphere_of_gauged_plane_limit hω G hi hiS (u ∘ σ) hK
      (hc.comp hσ.tendsto_atTop) (fun n ↦ hε (σ n)) (hε₀.comp hσ.tendsto_atTop)
      (hb.comp hσ.tendsto_atTop) (ht.comp hσ.tendsto_atTop) hΓ hΓK' hNC hΓCR hT hQ hNear
      (hσ.tendsto_atTop.eventually hA)
  exact ⟨σ,Γ,s,hσ,hΓ,hNorm,hNonconstant,hPos,hBound,hEq,hLim,hKall,hValues,hJets⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.continuationGaugedComplexGraph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.continuationGaugedComplexGraph_equation

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_sphere_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_sphere_of_normalized

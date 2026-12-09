module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorLocalNativeFinish
public import JainFirst.Unconditional.ContinuationBubbles.RescalingPlaneLimit
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! Native sphere extraction on an eventual exact compact window. This
variant covers the original shifted escaping-level sequences without
turning those sequences into global autonomous continuation strips. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {E H M Y W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

omit [I.Boundaryless] in
/-- On the real native interior the actual gauge graph is homogeneous for
the pullback of the fixed physical graph structure, even for local maps. -/
theorem local_gauged_complex_graph_equation
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M)) (hω : form.IsNondegenerate)
    {v : R2 → M} {z : ℂ} (hv : MDifferentiableAt IR I v (L z))
    (hEq : LocalContinuationEquation D v (L z)) :
    let w := G.symm ∘ fixedPhysicalGraph v ∘ L
    mfderiv IC IG w z Complex.I =
      SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hω D)
        (w z) (mfderiv IC IG w z (1 : ℂ)) := by
  let w := G.symm ∘ fixedPhysicalGraph v ∘ L
  have hd : MDifferentiableAt IC IG (fixedPhysicalGraph v ∘ L) z :=
    (mdifferentiableAt_id.prodMk hv).comp _
      ((Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff IC IR ∞ L).mdifferentiableAt (by simp))
  have hw : MDifferentiableAt IC IG w z :=
    (G.symm.contMDiff.mdifferentiableAt (by simp)).comp _ hd
  have hG := mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) hw
  have hGid : G ∘ w = fixedPhysicalGraph v ∘ L := funext fun _ ↦ G.apply_symm_apply _
  rw [hGid] at hG
  have hInject : Injective (mfderiv IG IG G (w z)) := by
    rw [← G.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (G.mfderivToContinuousLinearEquiv (by simp) (w z)).injective
  change mfderiv IC IG w z Complex.I = SmoothAlmostComplexStructure.pullback G
    (continuationPhysicalGraphACS hω D) (w z) (mfderiv IC IG w z (1 : ℂ))
  apply hInject
  rw [SmoothAlmostComplexStructure.mfderiv_pullback_apply G,
    show G (w z) = (fixedPhysicalGraph v ∘ L) z from congrFun hGid z]
  exact (DFunLike.congr_fun hG Complex.I).symm.trans
    ((local_physical_graph_complex_equation hω hv hEq).trans
      (congrArg (continuationPhysicalGraphACS hω D ((fixedPhysicalGraph v ∘ L) z))
        (DFunLike.congr_fun hG (1 : ℂ))))

/-- Whole-plane extraction for actual native maps which solve the chosen
data eventually on this fixed window. The passed density is required to
agree there with the original native equation and is accounted on its
original source, without requiring a global fixed-data sequence. -/
theorem exists_local_native_interior_sphere_of_normalized
    (hω : form.IsSymplectic) (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {i : M → Y} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,Y) ∞ i)
    {g : R2 × M → W} (hg : IsEmbedding g) (hg' : IsImmersion IG 𝓘(ℝ,W) ∞ g)
    (v : ℕ → R2 → M) {K : Set M} (hK : IsCompact K)
    (hSmooth : ∀ n, ContMDiffOn IR I ∞ (v n) closedStrip)
    (hConf : ∀ n, MapsTo (v n) closedStrip K)
    {z₀ : ℂ}
    (hEq : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1, LocalContinuationEquation D (v n) (L z))
    (e : ℕ → ℂ → ℝ) (hInt : ∀ n, Integrable (e n)) (hNonneg : ∀ n z, 0 ≤ e n z)
    (hDensity : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball z₀ 1, e n z = localContinuationDensity D (v n) (L z))
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (hR : Tendsto R atTop atTop) (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    (hScale : let f (n : ℕ) := g ∘ G.symm ∘ fixedPhysicalGraph (v n) ∘ L
      ∀ᶠ n in atTop, ε n * ‖fderivWithin ℝ (f n) complexStrip (c n)‖ = 1 ∧
        ∀ z ∈ complexStrip, dist (c n) z ≤ ε n * R n →
          ε n * ‖fderivWithin ℝ (f n) complexStrip z‖ ≤ 2)
    {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 z₀)
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ q in U, e n q) ≤ A) :
    ∃ (σ : ℕ → ℕ) (Γ : ℂ → R2 × M) (s : HolomorphicSphere (D.complexStructure.freezeSmooth (L z₀))),
      StrictMono σ ∧ ContMDiff IC IG ∞ Γ ∧ ‖fderiv ℝ (g ∘ Γ) 0‖ = 1 ∧
      (∃ x y, s.val x ≠ s.val y) ∧ 0 < s.area form ∧ s.area form ≤ A ∧
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = (G (Γ z)).2) ∧
      Tendsto (fun z ↦ (G (Γ z)).2) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      (∀ x, s.val x ∈ K) ∧
      TendstoLocallyUniformly (fun n ↦ g ∘ G.symm ∘ fixedPhysicalGraph (v (σ n)) ∘ L ∘
        StableExtraction.planeRescale (c (σ n)) (ε (σ n))) (g ∘ Γ) atTop ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt IG p ∘ G.symm ∘ fixedPhysicalGraph (v (σ n)) ∘ L ∘
          StableExtraction.planeRescale (c (σ n)) (ε (σ n))))
        (iteratedFDeriv ℝ k (extChartAt IG p ∘ Γ)) atTop (Γ ⁻¹' (extChartAt IG p).source) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hEq
  let τ (n : ℕ) := n + N
  have hτ : StrictMono τ := fun _ _ h ↦ Nat.add_lt_add_right h _
  let w (n : ℕ) := G.symm ∘ fixedPhysicalGraph (v (τ n)) ∘ L
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hω.2 D)
  let P := L '' closedBall z₀ 1
  let Kgraph := G.symm '' (P ×ˢ K)
  have hP : IsCompact P := (isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous
  have hKg : IsCompact Kgraph := (hP.prod hK).image G.symm.continuous
  have hw (n : ℕ) : ContMDiffOn IC IG ∞ (w n) (complexStrip ∩ ball z₀ 1) := by
    have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
    exact G.symm.contMDiff.comp_contMDiffOn
      ((contMDiff_id.contMDiffOn.prodMk (hSmooth (τ n))).comp hL.contMDiffOn
        (fun _ hz ↦ hz.1))
  have hCR (n : ℕ) (z : ℂ) (hz : z ∈ OpenC ∩ ball z₀ 1) :
      mfderiv IC IG (w n) z Complex.I = J (w n z) (mfderiv IC IG (w n) z (1 : ℂ)) := by
    have hz' : L z ∈ openStrip := hz.1
    have hv := (((hSmooth (τ n)).mono (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz')).mdifferentiableAt (by simp)
    exact local_gauged_complex_graph_equation G hω.2 hv (hN (τ n) (Nat.le_add_left _ _) _ hz)
  have hConfG (n : ℕ) : MapsTo (w n) (complexStrip ∩ ball z₀ 1) Kgraph := by
    intro z hz
    exact ⟨(L z,v (τ n) (L z)),⟨⟨z,ball_subset_closedBall hz.2,rfl⟩,hConf (τ n) hz.1⟩,rfl⟩
  obtain ⟨σ,Γ,hσ,hΓ,hΓCR,hNorm,hΓK,hValues,hT,hJets⟩ :=
    exists_smooth_plane_graph_limit_of_normalized hg hg' J hw hCR hKg hConfG
      (hc.comp hτ.tendsto_atTop) (hb.comp hτ.tendsto_atTop) (ht.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop)
      (hShrink.comp hτ.tendsto_atTop) (hτ.tendsto_atTop.eventually hScale)
  have hNC : ∃ x y, Γ x ≠ Γ y := by
    by_contra! h
    have hConst : g ∘ Γ = fun _ ↦ g (Γ 0) := funext fun x ↦ congrArg g (h x 0)
    rw [hConst,fderiv_const_apply,norm_zero] at hNorm
    exact zero_ne_one hNorm
  have hΓK' (z : ℂ) : (G (Γ z)).2 ∈ K := by
    obtain ⟨p,hp,hp'⟩ := hΓK z
    rw [← hp',G.apply_symm_apply]
    exact hp.2
  let θ := τ ∘ σ
  have hθ : StrictMono θ := hτ.comp hσ
  obtain ⟨s,hNonconstant,hPos,hBound,hE,hLim,hKall⟩ :=
    exists_native_interior_sphere_of_local_gauged_plane_limit hω G hi hiS (v ∘ θ)
      (fun n ↦ hSmooth (θ n)) hK (hc.comp hθ.tendsto_atTop) (fun n ↦ hε (θ n))
      (hε₀.comp hθ.tendsto_atTop) (hb.comp hθ.tendsto_atTop) (ht.comp hθ.tendsto_atTop)
      (hθ.tendsto_atTop.eventually hEq) hΓ hΓK' hNC hΓCR hT (e ∘ θ)
      (fun n ↦ hInt (θ n)) (fun n ↦ hNonneg (θ n)) (hθ.tendsto_atTop.eventually hDensity)
      hU hNear (hθ.tendsto_atTop.eventually hA)
  exact ⟨θ,Γ,s,hθ,hΓ,hNorm,hNonconstant,hPos,hBound,hE,hLim,hKall,hValues,hJets⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.local_gauged_complex_graph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.local_gauged_complex_graph_equation

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_local_native_interior_sphere_of_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_local_native_interior_sphere_of_normalized

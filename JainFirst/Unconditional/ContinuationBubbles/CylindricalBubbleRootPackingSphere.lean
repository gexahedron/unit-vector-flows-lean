module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionRescalingCore
public import JainFirst.StripBubbleEnergy
public import JainFirst.Unconditional.ContinuationBubbles.InteriorLocalNativeFinish
import all JainFirst.Unconditional.ContinuationBubbles.RescalingSelectedWindows

/-! A real selected whole-plane graph limit gives a genuine physical
sphere for the frozen original local coefficients. The limiting map
is not an abstract substitute for the normalized original graph. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "Ir" => 𝓘(ℝ,R2)
local notation "OpenC" => {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod Ir I

/-- A whole-plane branch, with no new extraction, gives a nonconstant
frozen physical sphere, paying its area from the original local mass.
Both value and every chart jet still follow the same actual rescaling. -/
theorem selected_native_packing_sphere_of_plane_graph
    (hf : form.IsSymplectic) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {i : M → V} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,V) ∞ i)
    (e : R2 × M → W) (he : IsEmbedding e) (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (a : ℕ → ℝ) {q : R2} {K : Set M} (hK : IsCompact K)
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate D' G u σ a (closedBall q 1) K)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {c : ℕ → ℂ} {ε : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1-(c n).im) / ε n) atTop atTop)
    (hLimit : PlaneGraphRescalingLimit e
      (SmoothAlmostComplexStructure.pullback G
        (continuationPhysicalGraphACS hf.isNondegenerate D'))
      (G.symm '' (closedBall q 1 ×ˢ K))
      (selectedWindowGaugedComplexGraph G u σ a ∘ τ) c ε)
    {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 (LInv q))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, selectedShiftedBubbleDensity u σ a n z) ≤ A) :
    ∃ (Γ : ℂ → R2 × M) (s : HolomorphicSphere (D'.complexStructure.freezeSmooth (L (LInv q)))),
      ContMDiff Ic Ig ∞ Γ ∧
      (∀ z, mfderiv Ic Ig Γ z Complex.I =
        SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf.isNondegenerate D')
          (Γ z) (mfderiv Ic Ig Γ z (1 : ℂ))) ∧
      (∀ z, (G (Γ z)).1 = L (LInv q)) ∧
      IntegrableOn (boundaryAreaDensity form (fun z ↦ (G (Γ z)).2) univ) univ ∧
      s.area form = ∫ z in (univ : Set ℂ), boundaryAreaDensity form (fun z ↦ (G (Γ z)).2) univ z ∧
      (∃ x y, s.val x ≠ s.val y) ∧ 0 < s.area form ∧ s.area form ≤ A ∧
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = (G (Γ z)).2) ∧
      Tendsto (fun z ↦ (G (Γ z)).2) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      (∀ x, s.val x ∈ K) ∧
      TendstoLocallyUniformly (fun n ↦ e ∘ selectedWindowGaugedComplexGraph G u σ a (τ n) ∘
        StableExtraction.planeRescale (c n) (ε n)) (e ∘ Γ) atTop ∧
      ∀ p k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt Ig p ∘ selectedWindowGaugedComplexGraph G u σ a (τ n) ∘
          StableExtraction.planeRescale (c n) (ε n)))
        (iteratedFDeriv ℝ k (extChartAt Ig p ∘ Γ)) atTop (Γ ⁻¹' (extChartAt Ig p).source) := by
  obtain ⟨Γ,hΓ,hCR,hNorm,hΓs,hVal,hTan,hJets⟩ := hLimit
  let v (n : ℕ) := selectedBubbleWindowMap u σ a (τ n)
  let d (n : ℕ) := selectedShiftedBubbleDensity u σ a (τ n)
  have hV (n : ℕ) : ContMDiffOn Ir I ∞ (v n) closedStrip :=
    (u (σ (τ n))).compactStripShift_smooth (a (τ n))
  have hLocal : ∀ᶠ n in atTop, ∀ z ∈ OpenC ∩ ball (LInv q) 1,
      LocalContinuationEquation D' (v n) (L z) ∧ d n z = localContinuationDensity D' (v n) (L z) := by
    filter_upwards [hτ.tendsto_atTop.eventually hInput.native] with n hn z hz
    exact hn z ⟨hz.1,ball_subset_closedBall (complexBall_subset_real_preimage q hz.2)⟩
  have hΓK (z : ℂ) : (G (Γ z)).2 ∈ K := by
    obtain ⟨x,hx,he⟩ := hΓs z
    rw [← he,G.apply_symm_apply]
    exact hx.2
  have hNC : ∃ x y, Γ x ≠ Γ y := by
    by_contra! h'
    have hConst : e ∘ Γ = fun _ ↦ e (Γ 0) := funext fun x ↦ congrArg e (h' x 0)
    rw [hConst,fderiv_const_apply,norm_zero] at hNorm
    exact zero_ne_one hNorm
  obtain ⟨s,hS,hP,hB,hRead,hInfinity,hSK⟩ := exists_native_interior_sphere_of_local_gauged_plane_limit
    (D := D') hf G hi hiS v hV hK hc hε hε₀ hb ht (hLocal.mono fun n hn z hz ↦ (hn z hz).1)
    hΓ hΓK hNC hCR hTan d (fun n ↦ (selected_shifted_bubble_density_control u σ a (τ n)).1)
    (fun n ↦ (selected_shifted_bubble_density_control u σ a (τ n)).2.1)
    (hLocal.mono fun n hn z hz ↦ (hn z hz).2) hU hNear (hτ.tendsto_atTop.eventually hA)
  have hSource (z : ℂ) : (G (Γ z)).1 = L (LInv q) := by
    have hV := he.isInducing.tendsto_nhds_iff.2
      ((tendstoLocallyUniformlyOn_univ.2 hVal).tendsto_at (mem_univ z))
    have h₁ := ((continuous_fst.comp G.contMDiff.continuous).tendsto (Γ z)).comp hV
    have h₂ := (Complex.equivRealProdCLM.continuous.tendsto (LInv q)).comp
      (tendsto_planeAffine c ε hc hε₀ z)
    have hEq (n : ℕ) : (G (selectedWindowGaugedComplexGraph G u σ a (τ n)
        (StableExtraction.planeRescale (c n) (ε n) z))).1 =
          L (StableExtraction.planeRescale (c n) (ε n) z) :=
      congrArg Prod.fst (selectedWindowGaugedComplexGraph_recover G u σ a (τ n) _)
    exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun n ↦ (hEq n).symm))
  have heq : (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) = fun z ↦ (G (Γ z)).2 := funext hRead
  have hArea : IntegrableOn (boundaryAreaDensity form (fun z ↦ (G (Γ z)).2) univ) univ := by
    have hI := StripCompactness.integrable_sphere_areaDensity (form := form) s
    rw [heq] at hI
    exact hI.integrableOn
  have hAreaEq : s.area form =
      ∫ z in (univ : Set ℂ), boundaryAreaDensity form (fun z ↦ (G (Γ z)).2) univ z := by
    rw [HolomorphicSphere.area,heq,setIntegral_univ]
  exact ⟨Γ,s,hΓ,hCR,hSource,hArea,hAreaEq,hS,hP,hB,hRead,hInfinity,hSK,hVal,hJets⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_native_packing_sphere_of_plane_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_native_packing_sphere_of_plane_graph


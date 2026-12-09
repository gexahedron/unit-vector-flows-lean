module

public import JainFirst.Unconditional.ContinuationJets.C0GradientTame
public import JainFirst.Unconditional.ContinuationJets.C0SmoothTame
public import JainFirst.Unconditional.ContinuationJets.CompactValues
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.RealJets
import all JainFirst.StripCompactnessRescaling

/-!
# Every physical graph jet from C0 convergence

The only analytic sequence hypotheses are its original smooth maps, locally
uniform values, and eventually exact equations and traces on every compact
source window. Compact images are derived on those same windows. The first
and higher derivative bounds are conclusions of the rescaling and elliptic
arguments. This theorem therefore applies both to a continuation center and
to either translated endpoint, without turning a translated continuation map
into a globally autonomous strip.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationJets

open Floer StripCompactness ContinuationCentralSmallEnergy ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M W F₀ H₀ N₀ F₁ H₁ N₁ F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

local notation "IG" => ModelWithCorners.prod IR I

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem complexify_graph_equation
    {w : R2 → R2 × M} {J : SmoothAlmostComplexStructure IG (R2 × M)}
    {z : ℂ} (hw : MDifferentiableAt IR IG w (L z))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (w (L z))) (mfderiv IR IG w (L z)).toLinearMap) :
    mfderiv IC IG (w ∘ L) z Complex.I =
      J (w (L z)) (mfderiv IC IG (w ∘ L) z (1 : ℂ)) := by
  have he : MDifferentiableAt IC IR L z :=
    (Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff IC IR ∞ L).mdifferentiableAt (by simp)
  have heq (a : ℂ) : mfderiv IC IG (w ∘ L) z a = mfderiv IR IG w (L z) (L a) := by
    rw [mfderiv_comp z hw he, mfderiv_eq_fderiv, Complex.equivRealProdCLM.fderiv]
    rfl
  rw [heq, heq, show L Complex.I = (0, 1) by rfl, show L (1 : ℂ) = (1, 0) by rfl]
  rw [isComplexLinearMap_stdComplexLine_iff] at h
  simp only [ContinuousLinearMap.coe_coe, stdComplexLineReal_eq, stdComplexLineImag_eq,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
  convert h using 1

/-- The actual smooth graph readout converges in every within-chart
spatial derivative on every compact closed-strip chart window. The same
full sequence is used. No gradient or higher-jet convergence is a premise. -/
theorem graph_readout_jets_of_locallyUniformly
    {form : SmoothTwoForm I M} (hf : form.IsNondegenerate)
    (J : SmoothAlmostComplexStructure IG (R2 × M))
    (hH : ∀ p (a : TangentSpace IG p), (J p a).1 = (-a.1.2, a.1.1))
    (hT : ∀ (p : R2 × M) (a : TangentSpace I p.2), a ≠ 0 →
      0 < form.eval₂ p.2 a (J p (0, a)).2)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ, W) ∞ e)
    {P : R2 × M → N} (hP : ContMDiff IG I' ∞ P)
    {w : ℕ → R2 → R2 × M} {v₀ : R2 → R2 × M}
    (hw : ∀ n, ContMDiffOn IR IG ∞ (w n) closedStrip)
    (hv₀ : ContinuousOn v₀ closedStrip)
    (hval : TendstoLocallyUniformlyOn w v₀ atTop closedStrip)
    (hLocalEquation : ∀ A : Set R2, IsCompact A → ∀ᶠ n in atTop,
      (∀ z ∈ openStrip ∩ A, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt (w n z)) (mfderiv IR IG (w n) z).toLinearMap) ∧
      (∀ z ∈ closedStrip ∩ A, z.2 = 0 →
        w n z ∈ {q : R2 | q.2 = 0} ×ˢ range j₀) ∧
      (∀ z ∈ closedStrip ∩ A, z.2 = 1 →
        w n z ∈ {q : R2 | q.2 = 1} ×ˢ range j₁)) :
    ∀ p (A : Set R2), IsCompact A →
      A ⊆ closedStrip ∩ (P ∘ v₀) ⁻¹' (extChartAt I' p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ w n) closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ v₀) closedStrip) atTop A := by
  have hLocalCompact (A : Set R2) (hA : IsCompact A) :
      ∃ K : Set (R2 × M), IsCompact K ∧
        ∀ n, MapsTo (w n) (closedStrip ∩ A) K := by
    obtain ⟨K, hK, hwK, _⟩ := exists_compact_target_of_locallyUniformlyOn
      (hA.inter_left (isClosed_Icc.preimage continuous_snd : IsClosed closedStrip))
      (inter_subset_left : closedStrip ∩ A ⊆ closedStrip)
      (fun n ↦ (hw n).continuousOn) hv₀ hval
    exact ⟨K, hK, hwK⟩
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hwc (n : ℕ) : ContMDiffOn IC IG ∞ (w n ∘ L) complexStrip :=
    (hw n).comp hL.contMDiffOn (fun _ hz ↦ hz)
  have hvc : ContinuousOn (v₀ ∘ L) complexStrip :=
    hv₀.comp Complex.equivRealProdCLM.continuous.continuousOn (fun _ hz ↦ hz)
  have hvalc : TendstoLocallyUniformlyOn (fun n ↦ w n ∘ L) (v₀ ∘ L) atTop complexStrip :=
    hval.comp L (fun _ hz ↦ hz) Complex.equivRealProdCLM.continuous.continuousOn
  have hCompactC (z₀ : ℂ) (_hz₀ : z₀ ∈ complexStrip) :
      ∃ K : Set (R2 × M), IsCompact K ∧
        ∀ n, MapsTo (w n ∘ L) (complexStrip ∩ ball z₀ 1) K := by
    obtain ⟨K, hK, hConf⟩ := hLocalCompact (L '' closedBall z₀ 1)
      ((isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous)
    exact ⟨K, hK, fun n z hz ↦ hConf n ⟨hz.1, mem_image_of_mem L (ball_subset_closedBall hz.2)⟩⟩
  have hEquationC (z₀ : ℂ) (_hz₀ : z₀ ∈ complexStrip) : ∀ᶠ n in atTop,
      (∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1,
        mfderiv IC IG (w n ∘ L) z Complex.I =
          J ((w n ∘ L) z) (mfderiv IC IG (w n ∘ L) z (1 : ℂ))) ∧
      (∀ z ∈ complexStrip ∩ ball z₀ 1, z.im = 0 →
        (w n ∘ L) z ∈ range (Prod.map (graphBoundaryLine 0) j₀)) ∧
      (∀ z ∈ complexStrip ∩ ball z₀ 1, z.im = 1 →
        (w n ∘ L) z ∈ range (Prod.map (graphBoundaryLine 1) j₁)) := by
    filter_upwards [hLocalEquation (L '' closedBall z₀ 1)
      ((isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous)] with n hn
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have hd : MDifferentiableAt IR IG (w n) (L z) :=
        (((hw n).mono (show openStrip ⊆ closedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz)).contMDiffAt
          ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.1)).mdifferentiableAt (by simp)
      exact complexify_graph_equation hd
        (hn.1 _ ⟨hz.1, mem_image_of_mem L (ball_subset_closedBall hz.2)⟩)
    · intro z hz h0
      rw [graphProductLabel_range]
      exact hn.2.1 _ ⟨hz.1, mem_image_of_mem L (ball_subset_closedBall hz.2)⟩ h0
    · intro z hz h1
      rw [graphProductLabel_range]
      exact hn.2.2 _ ⟨hz.1, mem_image_of_mem L (ball_subset_closedBall hz.2)⟩ h1
  have hGradient := tame_graph_compact_gradient_bound_of_locallyUniformly hf J hH hT
    hj₀ hj₁ hc₀ hc₁ he he' hwc hvc hvalc hCompactC hEquationC
  intro p A hA hChart k
  obtain ⟨B, hB⟩ := hA.bddAbove_image continuous_norm.continuousOn
  let r := max B 0 + 1
  let V := ball (0 : R2) r
  let C := closedBall (0 : R2) r
  have hAV : A ⊆ V := by
    intro z hz
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (hB (mem_image_of_mem _ hz)) (by dsimp [r]; linarith [le_max_left B 0])
  have hVC : V ⊆ C := ball_subset_closedBall
  obtain ⟨K, hK, hConf⟩ := hLocalCompact C (isCompact_closedBall _ _)
  have hvK : MapsTo v₀ (closedStrip ∩ V) K := by
    intro z hz
    exact hK.isClosed.mem_of_tendsto (hval.tendsto_at hz.1)
      (Eventually.of_forall fun n ↦ hConf n ⟨hz.1, hVC hz.2⟩)
  have hEquations : ∀ᶠ n in atTop,
      (∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt (w n z)) (mfderiv IR IG (w n) z).toLinearMap) ∧
      (∀ z ∈ closedStrip ∩ V, z.2 = 0 → w n z ∈ {q : R2 | q.2 = 0} ×ˢ range j₀) ∧
      (∀ z ∈ closedStrip ∩ V, z.2 = 1 → w n z ∈ {q : R2 | q.2 = 1} ×ˢ range j₁) :=
    (hLocalEquation C (isCompact_closedBall _ _)).mono fun n hn ↦
      ⟨fun z hz ↦ hn.1 z ⟨hz.1, hVC hz.2⟩,
        fun z hz ↦ hn.2.1 z ⟨hz.1, hVC hz.2⟩,
        fun z hz ↦ hn.2.2 z ⟨hz.1, hVC hz.2⟩⟩
  have hJets := (tame_graph_window_smooth_readback_eventually hf J hH hT
    hj₀ hj₁ hc₀ hc₁ he he' hP (show IsOpen V from isOpen_ball) hK
    (fun n z hz ↦ hConf n ⟨hz.1, hVC hz.2⟩) hvK
    (fun n ↦ (hw n).mono inter_subset_left) (hv₀.mono inter_subset_left)
    (hval.mono inter_subset_left) hEquations
    (fun Q hQ hQS ↦ hGradient Q hQ (fun z hz ↦ (hQS hz).1))).2 p k
  let T := (closedStrip ∩ V) ∩ (P ∘ v₀) ⁻¹' (extChartAt I' p).source
  have hPre : L ⁻¹' T =
      (complexStrip ∩ L ⁻¹' V) ∩ (P ∘ v₀ ∘ L) ⁻¹' (extChartAt I' p).source := rfl
  have hReal := real_strip_jets_of_complex
    (f := fun n ↦ extChartAt I' p ∘ P ∘ w n)
    (g := extChartAt I' p ∘ P ∘ v₀)
    (show T ⊆ closedStrip from fun _ hz ↦ hz.1.1) k (hPre.symm ▸ hJets)
  have hAT : A ⊆ T := fun z hz ↦ ⟨⟨(hChart hz).1, hAV hz⟩, (hChart hz).2⟩
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).1 (hReal.mono hAT)

end JainFirst.Unconditional.ContinuationJets

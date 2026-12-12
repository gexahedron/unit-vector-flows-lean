module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.RealJets
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.WindowCover
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OpenGraphWindow
public import JainFirst.Unconditional.ContinuationEndWindowPassage.LimitEquation
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactGradient
import all JainFirst.StripCompactnessRescaling

/-!
# Recover the real closed-strip jets and pass a fixed graph equation

The almost complex structure is fixed on the product including the
parameter plane. The original source translation will be part of the
graph map. The derivative in the first factor of the graph is zero.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open Floer StripCompactness ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "R2" => ℝ × ℝ
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- Smoothness and every within derivative in physical coordinates. -/
def SmoothJets (I : ModelWithCorners ℝ E H)
    (w : ℕ → R2 → M) (v : R2 → M) (V : Set R2) : Prop :=
  ContMDiffOn IR I ∞ v (closedStrip ∩ V) ∧
  ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ w n) closedStrip)
    (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop
    ((closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source)

omit [IsManifold I ∞ M] in
theorem real_jets {w : ℕ → R2 → M} {v : R2 → M} {V : Set R2}
    (hv : ContMDiffOn IC I ∞ (v ∘ L) (complexStrip ∩ L ⁻¹' V))
    (h : ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ w n ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source)) :
    SmoothJets I w v V := by
  have heL : ContMDiff IR IC ∞ Complex.equivRealProdCLM.symm :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff
  have hs : ContMDiffOn IR I ∞ v (closedStrip ∩ V) := by
    have hh := hv.comp heL.contMDiffOn (show MapsTo Complex.equivRealProdCLM.symm
        (closedStrip ∩ V) (complexStrip ∩ L ⁻¹' V) from fun z hz ↦ by
      exact ⟨hz.1,by simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hz.2⟩)
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hh
  refine ⟨hs,?_⟩
  intro p k
  let W := (closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source
  have hW : W ⊆ closedStrip := fun _ hz ↦ hz.1.1
  have hPre : L ⁻¹' W = (complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source := rfl
  exact real_strip_jets_of_complex hW k (hPre.symm ▸ h p k)

/-- A fixed almost complex structure passes to the graph limit in every
interior chart. No assertion about a varying physical equation is assumed. -/
theorem graph_limit_equation (J : SmoothAlmostComplexStructure I M)
    {w : ℕ → R2 → M} {v : R2 → M} {V : Set R2} (hV : IsOpen V)
    (hw : ∀ n, ContMDiffOn IR I ∞ (w n) closedStrip)
    (hval : TendstoLocallyUniformlyOn w v atTop (closedStrip ∩ V))
    (hj : SmoothJets I w v V)
    (he : ∀ z ∈ openStrip ∩ V, ∀ᶠ n in atTop,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J.almostComplexStructureAt (w n z))
        (mfderiv IR I (w n) z).toLinearMap) :
    ∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (v z)) (mfderiv IR I v z).toLinearMap := by
  intro z hz
  have hn : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.1)
      (fun _ hw' ↦ Ioo_subset_Icc_self hw')
  have hzS : z ∈ closedStrip ∩ V := ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hmem : z ∈ (closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I (v z)).source :=
    ⟨hzS,mem_extChartAt_source _⟩
  let R₁ := continuousMultilinearCurryFin1 ℝ R2 E
  have heq (f : R2 → E) :
      R₁ (iteratedFDerivWithin ℝ 1 f closedStrip z) = fderiv ℝ f z := by
    apply ContinuousLinearMap.ext
    intro d
    simp [R₁,iteratedFDerivWithin_one_apply
      (Extraction.SmallEnergy.uniqueDiffOn_closedStrip z hzS.1),fderivWithin_of_mem_nhds hn]
  have hjd : Tendsto (fun n ↦ fderiv ℝ (extChartAt I (v z) ∘ w n) z) atTop
      (𝓝 (fderiv ℝ (extChartAt I (v z) ∘ v) z)) := by
    have hc := (R₁.continuous.tendsto _).comp ((hj.2 (v z) 1).tendsto_at hmem)
    simpa only [Function.comp_def,heq] using hc
  have hu : ∀ᶠ n in atTop, MDifferentiableAt IR I (w n) z := Eventually.of_forall
    fun n ↦ ((hw n).contMDiffAt hn).mdifferentiableAt (by simp)
  have hv := (hj.1.contMDiffAt (inter_mem hn (hV.mem_nhds hz.2))).mdifferentiableAt (by simp)
  have hEq := he z hz
  simp only [isComplexLinearMap_stdComplexLine_iff, ContinuousLinearMap.coe_coe,
    stdComplexLineReal_eq,stdComplexLineImag_eq,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hEq ⊢
  let R : TangentBundle I M → TangentBundle I M :=
    fun p ↦ TotalSpace.mk' E p.proj (J p.proj p.2)
  have hR : ContMDiff I.tangent I.tangent ∞ R :=
    (J.toEndomorphism.contMDiff.comp (contMDiff_proj (TangentSpace I))).clm_bundle_apply contMDiff_id
  have hI := tendsto_tangent_of_chart_derivatives hu hv (hval.tendsto_at hzS) hjd (0,1)
  have h1 := tendsto_tangent_of_chart_derivatives hu hv (hval.tendsto_at hzS) hjd (1,0)
  have h1R := (hR.continuous.continuousAt.tendsto.comp h1).congr' (by
    filter_upwards [hEq] with n hn
    change (⟨w n z, J (w n z) (mfderiv IR I (w n) z (1,0))⟩ : TangentBundle I M) =
      ⟨w n z, mfderiv IR I (w n) z (0,1)⟩
    exact congrArg (fun y : TangentSpace I (w n z) ↦ (⟨w n z,y⟩ : TangentBundle I M)) hn.symm)
  exact congrArg (fun p : TangentBundle I M ↦ (p.2 : E)) (tendsto_nhds_unique hI h1R)

end JainFirst.Unconditional.CompactHomotopyEquationPassage

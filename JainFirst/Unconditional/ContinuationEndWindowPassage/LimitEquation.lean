module

public import JainFirst.StripBubble3Tangent
public import JainFirst.StripBubble4Regularity
import JainFirst.HomogeneousStripClosedLimit
public import JainFirst.Unconditional.Extraction.LevelChartConvergence
import all JainFirst.StripCompactnessRescaling

/-! The actual homogeneous equation passes through the canonical chart
jets to the unchanged manifold-valued limit. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer StripCompactness

set_option autoImplicit false

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form}

local notation "Iℂ" => 𝓘(ℝ, ℂ)

theorem homogeneous_equation_of_pointwise_first_jet {u : ℕ → ℂ → M} {v : ℂ → M} {z : ℂ}
    (hu : ∀ᶠ n in atTop, MDifferentiableAt Iℂ I (u n) z)
    (hv : MDifferentiableAt Iℂ I v z)
    (hval : Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hj : Tendsto (fun n ↦ fderiv ℝ (extChartAt I (v z) ∘ u n) z) atTop
      (𝓝 (fderiv ℝ (extChartAt I (v z) ∘ v) z)))
    (hEq : ∀ᶠ n in atTop, mfderiv Iℂ I (u n) z Complex.I =
      (D.complexStructure.freezeSmooth z.im) (u n z) (mfderiv Iℂ I (u n) z (1 : ℂ))) :
    mfderiv Iℂ I v z Complex.I =
      (D.complexStructure.freezeSmooth z.im) (v z) (mfderiv Iℂ I v z (1 : ℂ)) := by
  let J := D.complexStructure.freezeSmooth z.im
  let R : TangentBundle I M → TangentBundle I M :=
    fun p ↦ TotalSpace.mk' E p.proj (J p.proj p.2)
  have hR : ContMDiff I.tangent I.tangent ∞ R :=
    (J.toEndomorphism.contMDiff.comp (contMDiff_proj (TangentSpace I))).clm_bundle_apply contMDiff_id
  have hI := tendsto_tangent_of_chart_derivatives hu hv hval hj Complex.I
  have h1 := tendsto_tangent_of_chart_derivatives hu hv hval hj (1 : ℂ)
  have h1R := (hR.continuous.continuousAt.tendsto.comp h1).congr' (by
    filter_upwards [hEq] with n hn
    change (⟨u n z, J (u n z) (mfderiv Iℂ I (u n) z (1 : ℂ))⟩ : TangentBundle I M) =
      ⟨u n z, mfderiv Iℂ I (u n) z Complex.I⟩
    rw [hn])
  exact congrArg (fun p : TangentBundle I M ↦ (p.2 : E)) (tendsto_nhds_unique hI h1R)

/-- The limit has the original homogeneous equation at every interior
point, without extracting a second subsequence from the smooth one. -/
theorem homogeneous_equation_of_window_jets {u : ℕ → ℂ → M} {v : ℂ → M}
    {V : Set ℂ} (hV : IsOpen V)
    (hu : ∀ n, ContMDiffOn Iℂ I ∞ (u n) complexStrip)
    (hv : ContMDiffOn Iℂ I ∞ v (complexStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn u v atTop (complexStrip ∩ V))
    (hjet : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1 (extChartAt I p ∘ u n) complexStrip)
      (iteratedFDerivWithin ℝ 1 (extChartAt I p ∘ v) complexStrip) atTop
      ((complexStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source))
    (hEq : ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ V, ∀ᶠ n in atTop,
      mfderiv Iℂ I (u n) z Complex.I =
        (D.complexStructure.freezeSmooth z.im) (u n z) (mfderiv Iℂ I (u n) z (1 : ℂ))) :
    ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ V,
      mfderiv Iℂ I v z Complex.I =
        (D.complexStructure.freezeSmooth z.im) (v z) (mfderiv Iℂ I v z (1 : ℂ)) := by
  intro z hz
  have hOpen : IsOpen {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_im
  have hzS : z ∈ complexStrip ∩ V := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hnh : complexStrip ∈ 𝓝 z := mem_of_superset (hOpen.mem_nhds hz.1)
    (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hmem : z ∈ (complexStrip ∩ V) ∩ v ⁻¹' (extChartAt I (v z)).source :=
    ⟨hzS, mem_extChartAt_source _⟩
  have hfirst := HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
    (D := complexStrip) (U := (complexStrip ∩ V) ∩ v ⁻¹' (extChartAt I (v z)).source)
    (fun w hw ↦ Extraction.uniqueDiffOn_complexStrip w hw.1.1) (hjet (v z))
  have hjd := hfirst.tendsto_at hmem
  simp only [fderivWithin_of_mem_nhds hnh] at hjd
  exact homogeneous_equation_of_pointwise_first_jet
    (Eventually.of_forall fun n ↦ ((hu n).contMDiffAt hnh).mdifferentiableAt (by simp))
    ((hv.contMDiffAt (inter_mem hnh (hV.mem_nhds hz.2))).mdifferentiableAt (by simp))
    (hval.tendsto_at hzS) hjd (hEq z hz)

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.homogeneous_equation_of_window_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.homogeneous_equation_of_window_jets

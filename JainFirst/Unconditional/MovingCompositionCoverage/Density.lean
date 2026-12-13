module

public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence
public import JainFirst.Unconditional.MovingEndInverse.Density
import all JainFirst.Unconditional.MovingEndInverse.Density
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedReading
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-! The density on each of the two translated windows converges on the
entire interior. No extraction hypothesis is used. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingCompositionCoverage

open JainFirst.Unconditional.MovingEndInverse JainFirst.Unconditional.ContinuationLimitUniqueness

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

theorem density_of_reading [FiniteDimensional ℝ E]
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    {a : ℕ → ℝ} {D' : ContinuationData form} {l' h' : ChordInterval → Set M}
    {i o : C(ChordInterval,M)} (v : ContinuationStrip D' l' h' i o)
    (h : SmoothReading (I := I) (fun n ↦ (u n).map) a v.map)
    {q : R2} (hq : q ∈ openStrip)
    (hJ : ∀ᶠ n in atTop, ∀ p, (D n).complexStructure.tangentEndomorphism (q+(a n,0),p) =
      D'.complexStructure.tangentEndomorphism (q,p)) :
    Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q+(a n,0))) atTop
      (𝓝 (continuationDensity D' v.map q)) := by
  have hN : closedStrip ∈ 𝓝 q := Filter.mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  let f (n : ℕ) := stripMap (compactStripShift (a n) (u n).map)
  let g := stripMap v.map
  have hv : Tendsto (fun n ↦ f n q) atTop (𝓝 (g q)) := by
    simpa only [f,g,stripMap_compactStripShift_add,comp_apply] using!
      h.values.tendsto_at (show q ∈ closedStrip from Ioo_subset_Icc_self hq)
  let J := D'.complexStructure.freezeSmooth q
  let R : TangentBundle I M → TangentBundle I M :=
    fun p ↦ TotalSpace.mk' E p.proj (J p.proj p.2)
  have hR : ContMDiff I.tangent I.tangent ∞ R :=
    (J.toEndomorphism.contMDiff.comp (contMDiff_proj (TangentSpace I))).clm_bundle_apply contMDiff_id
  have ha := tendsto_tangent_of_chart_derivatives (u := f) (x := q)
    (Eventually.of_forall fun n ↦
      (((u n).compactStripShift_smooth (a n)).contMDiffAt hN).mdifferentiableAt (by simp))
    ((v.smooth.contMDiffAt hN).mdifferentiableAt (by simp))
    hv (h.firstJetReading.first q hq) (1,0)
  have hb := (hR.continuous.tendsto _).comp ha
  have ht := (form.isSmoothForm.of_le (by simp)).tendsto_apply hv
    (v := fun n ↦ ![mfderiv IR I (f n) q (1,0), J (f n q) (mfderiv IR I (f n) q (1,0))])
    (v₀ := ![mfderiv IR I g q (1,0),J (g q) (mfderiv IR I g q (1,0))])
    (fun j ↦ by fin_cases j; exact ha; exact hb)
  simp only [J,ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at ht
  rw [continuationDensity, v.timeDerivative_eq_complexStructure hq, SmoothBundleForm.eval₂_apply]
  refine ht.congr' ?_
  filter_upwards [hJ] with n hn
  simpa only [SmoothBundleForm.eval₂_apply] using! shifted_density (D' := D') (u n) (a n) hq hn

end JainFirst.Unconditional.MovingCompositionCoverage

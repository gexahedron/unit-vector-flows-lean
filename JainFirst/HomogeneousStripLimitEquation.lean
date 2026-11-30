module

public import JainFirst.HomogeneousStripInteriorJets
public import JainFirst.StripCompactnessFreezing
import all JainFirst.StripBubble3ManifoldJets
import all JainFirst.StripBubble3Plane
import all JainFirst.StripBubble3NativePlane
import all JainFirst.StableExtraction3Source
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The actual strip equation on the smooth interior limit

The coordinate limit uses the fixed native coefficient at each evaluation
time. Canonical first jets pass the equation back to the actual tangent space.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- A smooth native interior limit with canonical first-jet convergence solves
the original homogeneous, strip-time-dependent equation. -/
theorem homogeneousStrip_limit_equation
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩS : Ω ⊆ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1})
    {v : ℂ → M} (hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v Ω)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop Ω)
    (hjets : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ 1 (extChartAt I p ∘ (u n).complexMap))
      (iteratedFDeriv ℝ 1 (extChartAt I p ∘ v)) atTop
        (Ω ∩ v ⁻¹' (extChartAt I p).source))
    {z : ℂ} (hz : z ∈ Ω) :
    mfderiv 𝓘(ℝ, ℂ) I v z Complex.I =
      D.complexStructure.freezeSmooth z.im (v z) (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ)) := by
  let p := v z
  let χ := extChartAt I p
  let J := D.complexStructure.freezeSmooth z.im
  have hp : v z ∈ χ.source := mem_extChartAt_source p
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) I v z :=
    (hv.contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt (by simp)
  have humd (n : ℕ) : MDifferentiableAt 𝓘(ℝ, ℂ) I (u n).complexMap z :=
    (((u n).complexMap_smoothOn hΩS).contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt (by simp)
  have hlim := hval.tendsto_at hz
  have hχlim := ((continuousOn_extChartAt p).continuousAt
    ((isOpen_extChartAt_source p).mem_nhds hp)).tendsto.comp hlim
  have hder := (HigherConvergence.tendstoLocallyUniformlyOn_fderiv_of_first_jets
    (hjets p)).tendsto_at (show z ∈ Ω ∩ v ⁻¹' χ.source from ⟨hz, hp⟩)
  have hJc : ContinuousAt (J.inChart p) (χ (v z)) :=
    (J.contDiffOn_inChart p).continuousOn.continuousAt
      ((isOpen_extChartAt_target p).mem_nhds (χ.map_source hp))
  have hcoef := hJc.tendsto.comp hχlim
  have heq : ∀ᶠ n in atTop,
      fderiv ℝ (χ ∘ (u n).complexMap) z Complex.I =
        J.inChart p (χ ((u n).complexMap z)) (fderiv ℝ (χ ∘ (u n).complexMap) z 1) := by
    filter_upwards [hlim.eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with n hn
    simpa only [fderivWithin_univ] using HigherConvergence.extChart_cauchyRiemann
      (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := z)) (humd n).mdifferentiableWithinAt hn J
      (by simpa only [mfderivWithin_univ] using (u n).complexMap_equation hH (hΩS hz))
  have happly : Continuous (fun q : (E →L[ℝ] E) × (ℂ →L[ℝ] E) ↦ q.1 (q.2 1)) :=
    continuous_fst.clm_apply ((ContinuousLinearMap.apply ℝ E (1 : ℂ)).continuous.comp continuous_snd)
  have hcr := tendsto_nhds_unique_of_eventuallyEq
    (((ContinuousLinearMap.apply ℝ E Complex.I).continuous.tendsto _).comp hder)
    ((happly.tendsto _).comp (hcoef.prodMk_nhds hder)) (by
      filter_upwards [heq] with n hn
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using hn)
  have hread := StableExtraction.fderivWithin_read_extChart uniqueDiffWithinAt_univ
    hmd.mdifferentiableWithinAt hp
  simp only [fderivWithin_univ, mfderivWithin_univ] at hread
  change fderiv ℝ (χ ∘ v) z Complex.I = J.inChart p (χ (v z))
    (fderiv ℝ (χ ∘ v) z 1) at hcr
  rw [hread Complex.I, hread 1, mfderiv_extChartAt_self, J.inChart_extChartAt_self] at hcr
  exact hcr

end JainFirst.Floer

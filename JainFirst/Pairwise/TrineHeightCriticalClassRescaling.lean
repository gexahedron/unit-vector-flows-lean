module

public import JainFirst.Pairwise.TrineHeightCriticalClassSource
import all JainFirst.HamiltonianFirstBubbleData

/-!
# The physical disc profile on the retained affine scales

The original zeroth embedded jets recover convergence of the actual maps.
The disc branch's boundary centres identify its literal affine charts with
the native lower or upper boundary rescalings, including the upper sign.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁} {u : ℕ → Strip D input output}
  {e : M → W} {upper : Bool} {z₀ : ℂ} {A : ℝ}

namespace PhysicalFirstBubbleWitness

/-- The limiting concentration point lies on the same physical boundary
as the retained disc centres. -/
theorem disc_point_im
    (w : PhysicalFirstBubbleWitness u e upper z₀ A)
    (d : HolomorphicDisc I (if upper then L₁ else L₀)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) : z₀.im = (if upper then 1 else 0) := by
  apply tendsto_nhds_unique
    (Complex.continuous_im.tendsto z₀ |>.comp w.center_tendsto)
  exact tendsto_const_nhds.congr fun n ↦ (w.boundary_center d hd n).symm

/-- Literal boundary-centred affine charts, with the complex-linear upper
half-turn retained. -/
theorem disc_chart_eq_boundaryAffine
    (w : PhysicalFirstBubbleWitness u e upper z₀ A)
    (d : HolomorphicDisc I (if upper then L₁ else L₀)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) (n : ℕ) :
    w.component.chart upper (w.center n) (w.scale n) =
      boundaryAffine upper (w.center n).re (w.scale n) := by
  have hc : w.center n = ((w.center n).re : ℂ) +
      (((if upper then 1 else 0 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.I_re, zero_add, mul_one,
        mul_zero, add_zero] using w.boundary_center d hd n
  funext z
  rw [hd]
  nth_rw 1 [hc]
  cases upper <;> simp [PhysicalFirstBubbleComponent.chart, boundaryAffine, Complex.real_smul]

/-- Actual map convergence on the full closed half-plane follows from
the witness's zeroth jets on its original source subsequence. -/
theorem disc_rescaling_convergence (he : Isometry e)
    (w : PhysicalFirstBubbleWitness u e upper z₀ A)
    (d : HolomorphicDisc I (if upper then L₁ else L₀)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    TendstoLocallyUniformlyOn
      (fun n ↦ (u (w.sub n)).complexMap ∘ boundaryAffine upper (w.center n).re (w.scale n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane := by
  have hChart' (n : ℕ) :
      PhysicalFirstBubbleComponent.chart
        (Sum.inr d : PhysicalFirstBubbleComponent (if upper then L₁ else L₀)
          (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
        upper (w.center n) (w.scale n) =
      boundaryAffine upper (w.center n).re (w.scale n) := by
    simpa only [hd] using w.disc_chart_eq_boundaryAffine d hd n
  have hJets := w.embedded_jets 0
  simp only [hd, PhysicalFirstBubbleComponent.locus, hChart'] at hJets
  let E₀ := continuousMultilinearCurryFin0 ℝ ℂ W
  have hF := E₀.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn hJets
  have hF' : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ (u (w.sub n)).complexMap ∘ boundaryAffine upper (w.center n).re (w.scale n))
      (e ∘ w.limit) atTop boundaryHalfPlane := by
    simpa only [E₀, Function.comp_def, continuousMultilinearCurryFin0_apply,
      iteratedFDerivWithin_zero_apply] using hF
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx ↦ ?_
  obtain ⟨K, hK, hU⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hF' ε hε x hx
  refine ⟨K ∩ boundaryHalfPlane, inter_mem hK self_mem_nhdsWithin,
    hU.mono fun n hn z hz ↦ ?_⟩
  have hZ : z ∈ w.component.locus := by
    simpa only [hd, PhysicalFirstBubbleComponent.locus] using hz.2
  have hR : d.val ((z - Complex.I) / (z + Complex.I)) = w.limit z := by
    simpa only [hd, PhysicalFirstBubbleComponent.read] using w.relation hZ
  rw [hR, ← he.dist_eq]
  exact hn z hz.1

end PhysicalFirstBubbleWitness

end JainFirst.StripCompactness

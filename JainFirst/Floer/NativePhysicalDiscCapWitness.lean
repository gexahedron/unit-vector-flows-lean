module

public import JainFirst.Floer.NativeStripBoundaryScaleDiscClass
public import JainFirst.HamiltonianFirstBubbleData
import all JainFirst.HamiltonianFirstBubbleData

/-!
# Labelled local filling of the exact native first-bubble witness

The existing first-bubble witness provides the literal physical centers,
shrinking positive scales, true label of the holomorphic limit, and
zeroth jets. These data produce the actual patch filling and recover its
integral relative class on the same extracted subsequence, without an
extra convergence premise or a choice of an unrelated limit disc.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The selected original component in the disc branch has a literal
filled affine window carrying its actual complex-oriented relative class.
Only the earlier native witness is read; no extra profile convergence
or class identity is assumed. -/
theorem PhysicalFirstBubbleWitness.exists_eventually_boundaryScale_discClass
    (hω : form.IsSymplectic) {upper : Bool} {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j)
    (hLabel : (if upper then L₁ else L₀) = range j)
    {u : ℕ → Strip P input output} {e : M → W} (he : Isometry e) {z₀ : ℂ} {A : ℝ}
    (b : PhysicalFirstBubbleWitness u e upper z₀ A)
    (d : HolomorphicDisc IM (if upper then L₁ else L₀)
      (P.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hb : b.component = .inr d) :
    ∃ r > (0 : ℝ), ∃ R > r, ∀ᶠ n in atTop,
      ∃ f : LabelledContinuousDisc (if upper then L₁ else L₀),
        (∀ z : ℂ, ∀ hz : z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          f.map (boundaryScaleCayley z hz) =
            (u (b.sub n)).complexMap (b.component.chart upper (b.center n) (b.scale n) z)) ∧
        (∀ w ∈ boundaryScaleExterior R, f.map w = d.val 1) ∧
        f.relClass = d.val.relClass := by
  have hChart (n : ℕ) : b.component.chart upper (b.center n) (b.scale n) =
      boundaryAffine upper (b.center n).re (b.scale n) := by
    have hc : b.center n = ((b.center n).re : ℂ) + ((if upper then 1 else 0 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp
      · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, zero_add, mul_one, mul_zero, add_zero] using b.boundary_center d hb n
    funext z
    rw [hb]
    nth_rw 1 [hc]
    cases upper <;> simp [PhysicalFirstBubbleComponent.chart, boundaryAffine, Complex.real_smul]
  have hChart' (n : ℕ) :
      PhysicalFirstBubbleComponent.chart
        (Sum.inr d : PhysicalFirstBubbleComponent (if upper then L₁ else L₀)
          (P.complexStructure.freezeSmooth (if upper then 1 else 0))) upper (b.center n) (b.scale n) =
      boundaryAffine upper (b.center n).re (b.scale n) := by
    simpa only [hb] using hChart n
  have hJets := b.embedded_jets 0
  simp only [hb, PhysicalFirstBubbleComponent.locus, hChart'] at hJets
  let E₀ := continuousMultilinearCurryFin0 ℝ ℂ W
  have hF := E₀.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn hJets
  have hF' : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ (u (b.sub n)).complexMap ∘ boundaryAffine upper (b.center n).re (b.scale n))
      (e ∘ b.limit) atTop boundaryHalfPlane := by
    simpa only [E₀, Function.comp_def, continuousMultilinearCurryFin0_apply,
      iteratedFDerivWithin_zero_apply] using hF
  have hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u (b.sub n)).complexMap ∘ boundaryAffine upper (b.center n).re (b.scale n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx ↦ ?_
    obtain ⟨K, hK, hU⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hF' ε hε x hx
    refine ⟨K ∩ boundaryHalfPlane, inter_mem hK self_mem_nhdsWithin, hU.mono fun n hn z hz ↦ ?_⟩
    have hZ : z ∈ b.component.locus := by simpa only [hb, PhysicalFirstBubbleComponent.locus] using hz.2
    have hR : d.val ((z - Complex.I) / (z + Complex.I)) = b.limit z := by
      simpa only [hb, PhysicalFirstBubbleComponent.read] using b.relation hZ
    rw [hR, ← he.dist_eq]
    exact hn z hz.1
  simpa only [hChart, Function.comp_apply] using exists_eventually_actualStrip_boundaryScale_discClass
    hω upper hj hLabel (u ∘ b.sub) d (fun n ↦ (b.center n).re) b.scale
    (fun n ↦ (b.scale_pos n).le) b.scale_tendsto_zero hConv

end JainFirst.StripCompactness

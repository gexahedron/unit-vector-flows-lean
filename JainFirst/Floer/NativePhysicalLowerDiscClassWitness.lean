module

public import JainFirst.Floer.NativeStripBoundaryScaleGlobalDiscClass
public import JainFirst.Floer.NativePhysicalDiscCapWitness
import all JainFirst.HamiltonianFirstBubbleData
import all JainFirst.Floer.StripClassCore

/-!
# Exact global class from the native actual first lower-disc witness

The existing witness supplies the same literal centers, positive scales,
and zeroth jets of the original strips. This recovers the global class
of the explicit complementary map plus the native disc, without adding
a convergence or class-conservation premise to the selected witness.
-/

public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm IM M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The selected lower-disc branch itself supplies the analytic profile
needed for the exact global signed class splitting. -/
theorem PhysicalFirstBubbleWitness.exists_eventually_lowerDisc_classDifference
    {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ret : SquareNeighborhoodRetracts M F' L₀ L₁) (hCompact : IsCompact L₀)
    (hω : form.IsSymplectic) {j : N → M}
    (hj : hω.isNondegenerate.IsLagrangianEmbedding IN j) (hLabel : L₀ = range j)
    {u : ℕ → Strip P input output} {e : M → W} (he : Isometry e) {z₀ : ℂ} {A : ℝ}
    (b : PhysicalFirstBubbleWitness u e false z₀ A)
    (d : HolomorphicDisc IM L₀ (P.complexStructure.freezeSmooth 0))
    (hb : b.component = .inr d) :
    ∃ (r : ℝ) (_hr : 0 < r) (R : ℝ) (_hrR : r < R), ∀ᶠ n in atTop,
      ∃ (g k : C(ChordInterval × ChordInterval,M))
        (hk₀ : ∀ x, k (x,0) ∈ L₀) (hk₁ : ∀ x, k (x,1) ∈ L₁),
        let l := stripParameter ((b.center n).re-b.scale n*R)
        let h := stripParameter ((b.center n).re+b.scale n*R)
        let m := chordParameter (b.scale n*R)
        (∀ z ∈ Icc l h ×ˢ Iic m, k z = d.val 1) ∧
        (∀ z ∈ lowerRectangleExterior l h m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (lowerSeamSquareRead (b.center n).re (b.scale n) z) =
            (u (b.sub n)).map (lowerSeamSquareRead (b.center n).re (b.scale n) z)) ∧
        (∀ t, k (0,t) = output.val t ∧ k (1,t) = input.val t) ∧
        (∀ x, k (x,1) = (u (b.sub n)).map (x,1)) ∧
        (u (b.sub n)).polygonClass - signedSquareClass (stripLabels L₀ L₁) false true k hk₀ hk₁ =
          lowerNativeDiscLabelClass L₀ L₁ (d.val.relClass : DiscClass L₀) := by
  have hChart (n : ℕ) : b.component.chart false (b.center n) (b.scale n) =
      boundaryAffine false (b.center n).re (b.scale n) := by
    have hc : b.center n = ((b.center n).re : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp
      · simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, zero_add, mul_one, mul_zero, add_zero, Bool.false_eq_true,
          ite_false] using b.boundary_center d hb n
    funext z
    rw [hb]
    nth_rw 1 [hc]
    simp [PhysicalFirstBubbleComponent.chart, boundaryAffine, Complex.real_smul]
  have hChart' (n : ℕ) :
      PhysicalFirstBubbleComponent.chart
        (Sum.inr d : PhysicalFirstBubbleComponent (if false then L₁ else L₀)
          (P.complexStructure.freezeSmooth (if false then 1 else 0))) false (b.center n) (b.scale n) =
      boundaryAffine false (b.center n).re (b.scale n) := by
    simpa only [hb] using hChart n
  have hJets := b.embedded_jets 0
  simp only [hb, PhysicalFirstBubbleComponent.locus, hChart'] at hJets
  let E₀ := continuousMultilinearCurryFin0 ℝ ℂ W
  have hF := E₀.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn hJets
  have hF' : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ (u (b.sub n)).complexMap ∘ boundaryAffine false (b.center n).re (b.scale n))
      (e ∘ b.limit) atTop boundaryHalfPlane := by
    simpa only [E₀, Function.comp_def, continuousMultilinearCurryFin0_apply,
      iteratedFDerivWithin_zero_apply] using hF
  have hConv : TendstoLocallyUniformlyOn
      (fun n ↦ (u (b.sub n)).complexMap ∘ boundaryAffine false (b.center n).re (b.scale n))
      (fun z ↦ d.val ((z - Complex.I) / (z + Complex.I))) atTop boundaryHalfPlane := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x hx ↦ ?_
    obtain ⟨K, hK, hU⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hF' ε hε x hx
    refine ⟨K ∩ boundaryHalfPlane, inter_mem hK self_mem_nhdsWithin, hU.mono fun n hn z hz ↦ ?_⟩
    have hZ : z ∈ b.component.locus := by simpa only [hb, PhysicalFirstBubbleComponent.locus] using hz.2
    have hR : d.val ((z - Complex.I) / (z + Complex.I)) = b.limit z := by
      simpa only [hb, PhysicalFirstBubbleComponent.read] using b.relation hZ
    rw [hR, ← he.dist_eq]
    exact hn z hz.1
  exact exists_eventually_actualStrip_lowerDisc_class_difference ret hCompact hω hj hLabel
    (u ∘ b.sub) d (fun n ↦ (b.center n).re) b.scale b.scale_pos b.scale_tendsto_zero hConv

end JainFirst.StripCompactness

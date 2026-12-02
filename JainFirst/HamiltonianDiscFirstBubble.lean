module

public import JainFirst.HamiltonianFirstBubbleData
public import JainFirst.StripBubble4Rescaling
import all JainFirst.StripBubble3NativePlane
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble3Boundary

/-! # A retained physical disc in the actual finite-distance Hofer branch -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}


/-- The actual finite-distance Hofer branch constructs full physical first-bubble
readouts, without a supplied limiting map or physical convergence premise. -/
theorem exists_physicalFirstBubble_of_finite_boundary_distance
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j : N → M}
    (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (upper : Bool)
    (hlabel : (if upper then L₁ else L₀) = range j)
    (u : ℕ → Strip P input output)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {z₀ : ℂ}
    (hc : ∀ n, c n ∈ complexStrip) (hcentre : Tendsto c atTop (𝓝 z₀))
    (hz₀ : z₀.im = if upper then 1 else 0)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop) {b : ℝ} (hb : 0 ≤ b)
    (hgap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
      atTop (𝓝 b))
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (chordFlowStraightenedStrip hω (u n)).complexMap)
        complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (chordFlowStraightenedStrip hω (u n)).complexMap)
          complexStrip y‖ ≤ 2)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    Nonempty (PhysicalFirstBubbleWitness u e upper z₀ A) := by
  let d (n : ℕ) := (if upper then 1 - (c n).im else (c n).im) / ε n
  let p (n : ℕ) : ℂ := (d n : ℂ) * Complex.I
  have hd (n : ℕ) : 0 ≤ d n := by
    apply div_nonneg _ (hε n).le
    cases upper
    · exact (hc n).1
    · exact sub_nonneg.2 (hc n).2
  have hp (n : ℕ) : p n ∈ boundaryHalfPlane := by simp [p, boundaryHalfPlane, hd n]
  have hp₀ : (b : ℂ) * Complex.I ∈ boundaryHalfPlane := by simp [boundaryHalfPlane, hb]
  have hplim : Tendsto p atTop (𝓝 ((b : ℂ) * Complex.I)) :=
    (continuous_ofReal.tendsto b |>.comp hgap).mul_const Complex.I
  have hgp (n : ℕ) : boundaryAffine upper (c n).re (ε n) (p n) = c n := by
    cases upper <;> apply Complex.ext <;>
      simp [boundaryAffine, p, d, mul_div_cancel₀, (hε n).ne']
  have hbd (m : ℕ) : ∃ C, ∀ᶠ n in atTop,
      ∀ z ∈ boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 2),
        ε n * ‖fderivWithin ℝ (e ∘ (chordFlowStraightenedStrip hω (u n)).complexMap) complexStrip
          (boundaryAffine upper (c n).re (ε n) z)‖ ≤ C := by
    refine ⟨2, ?_⟩
    have hsmall : ∀ᶠ n in atTop, ε n * ((m : ℝ) + 2) ≤ 1 := by
      have ht : Tendsto (fun n ↦ ε n * ((m : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using hε₀.mul_const ((m : ℝ) + 2)
      exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
    filter_upwards [hscale, hgap.eventually (gt_mem_nhds (lt_add_one b)),
      hR.eventually_ge_atTop (b + 1 + ((m : ℝ) + 2)), hsmall] with n hn hdn hRn hs z hz
    apply hn.2 _ (boundaryAffine_mem_strip upper (c n).re (hε n).le hs hz)
    have hdist : dist (boundaryAffine upper (c n).re (ε n) (p n))
        (boundaryAffine upper (c n).re (ε n) z) = ε n * ‖p n - z‖ := by
      rw [dist_eq_norm]
      have heq : boundaryAffine upper (c n).re (ε n) (p n) -
          boundaryAffine upper (c n).re (ε n) z =
          (if upper then -(ε n : ℂ) else (ε n : ℂ)) * (p n - z) := by
        cases upper <;> dsimp [boundaryAffine] <;> ring
      rw [heq, norm_mul]
      cases upper <;> simp [abs_of_pos (hε n)]
    have hdistc : dist (c n) (boundaryAffine upper (c n).re (ε n) z) =
        ε n * ‖p n - z‖ :=
      (congrArg (fun q : ℂ ↦ dist q (boundaryAffine upper (c n).re (ε n) z))
        (hgp n).symm).trans hdist
    rw [hdistc]
    apply mul_le_mul_of_nonneg_left _ (hε n).le
    have hpn : ‖p n‖ = d n := by simp [p, abs_of_nonneg (hd n)]
    calc
      ‖p n - z‖ ≤ ‖p n‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ b + 1 + ((m : ℝ) + 2) := by
        rw [hpn]
        exact add_le_add hdn.le (mem_closedBall_zero_iff.1 hz.2)
      _ ≤ R n := hRn
  obtain ⟨d₀, σ, v, v₀, hσ, hnc, harea, _, hv, _, _, hrel,
      _, hi, heq, hjets, hchartjets, hmass, hshrink, hfull, _⟩ :=
    exists_hamiltonian_disc_witness_of_boundary_rescaling hω he he' hL upper hlabel u
      hε hε₀ hbd hp hp₀ hplim (hscale.mono fun n hn ↦ by simpa only [hgp] using hn.1) hA
  let q : PhysicalFirstBubbleComponent (if upper then L₁ else L₀)
      (P.complexStructure.freezeSmooth (if upper then 1 else 0)) := .inr d₀
  let center (n : ℕ) : ℂ := ((c (σ n)).re : ℂ) + ((if upper then 1 else 0 : ℝ) : ℂ) * Complex.I
  have hchart (n : ℕ) : q.chart upper (center n) (ε (σ n)) =
      boundaryAffine upper (c (σ n)).re (ε (σ n)) := by
    funext z
    cases upper <;> simp [q, PhysicalFirstBubbleComponent.chart, center,
      boundaryAffine, Complex.real_smul]
  have hcenter : Tendsto center atTop (𝓝 z₀) := by
    have hRe := (Complex.continuous_ofReal.tendsto z₀.re).comp
      ((continuous_re.tendsto z₀).comp (hcentre.comp hσ.tendsto_atTop))
    have he : (z₀.re : ℂ) + ((if upper then 1 else 0 : ℝ) : ℂ) * Complex.I = z₀ := by
      apply Complex.ext <;> simp [hz₀]
    simpa only [center, he, Function.comp_def] using hRe.add_const
      (((if upper then 1 else 0 : ℝ) : ℂ) * Complex.I)
  refine ⟨{
    component := q
    sub := σ
    strictMono := hσ
    center := center
    scale := ε ∘ σ
    scale_pos := fun n ↦ hε (σ n)
    scale_tendsto_zero := hε₀.comp hσ.tendsto_atTop
    center_tendsto := hcenter
    boundary_center := ?_
    source_inclusion := ?_
    limit := v
    smooth := hv
    relation := hrel
    nonconstant := hnc
    area_integrable := hi
    area_eq := heq
    area_le := harea
    embedded_jets := ?_
    chart_jets := ?_
    compact_mass := ?_
    shrinking := hshrink
    full_mass := ?_ }⟩
  · intro _ _ n
    simp [center]
  · intro K hK hKS
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have ht : Tendsto (fun n ↦ ε (σ n) * B) atTop (𝓝 0) := by
      simpa using (hε₀.comp hσ.tendsto_atTop).mul_const B
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn z hz
    change q.chart upper (center n) (ε (σ n)) z ∈ complexStrip
    rw [hchart]
    exact boundaryAffine_mem_strip upper (c (σ n)).re (hε (σ n)).le hn.le
      ⟨hKS hz, hB hz⟩
  · intro k
    simpa only [hchart, q, PhysicalFirstBubbleComponent.locus, Function.comp_def] using hjets k
  · intro p k
    simpa only [hchart, q, PhysicalFirstBubbleComponent.locus, Function.comp_def] using hchartjets p k
  · intro K hK hKS
    simpa only [hchart, q, PhysicalFirstBubbleComponent.locus, Function.comp_def] using hmass K hK hKS
  · simpa only [hchart, q, PhysicalFirstBubbleComponent.locus, PhysicalFirstBubbleComponent.area,
      Function.comp_def] using hfull

end JainFirst.StripCompactness

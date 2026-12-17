module

public import JainFirst.StripBubble4Rescaling
public import JainFirst.StripBubble4Sphere
import all JainFirst.StripBubble3NativePlane
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble3Boundary

/-!
# Boundary bubbles from actual native derivative blow-up

Closed-source Hofer normalization and the source trichotomy discharge the
rescaling hypotheses. Finite distance to the other edge contradicts the
attaching point. The remaining branches produce a genuine disc or sphere for
the prescribed boundary structure, without a supplied limit or gradient bound.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm Iₘ M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- Actual embedded derivative blow-up at either closed edge produces a
nonconstant sphere or a nonconstant boundary disc for the prescribed `J₀`,
each with area bounded by the original native energy bound. In the disc branch,
compact shrinking native footprints carry its full area. -/
theorem exists_bubble_of_native_boundary_derivative_blowup
    (hω : form.IsSymplectic) {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e) {j : N → M}
    (hL : hω.2.IsLagrangianEmbedding I' j) (upper : Bool)
    (hlabel : (if upper then L₁ else L₀) = range j)
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hfixed : D.complexStructure.freezeSmooth (if upper then 1 else 0) = J₀)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ complexStrip)
    (hz₀ : z₀.im = if upper then 1 else 0) (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (z n)‖) atTop atTop)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    (∃ s : Floer.HolomorphicSphere J₀,
      (∃ x y, s.val x ≠ s.val y) ∧ s.area form ≤ A) ∨
    (∃ d : Floer.HolomorphicDisc Iₘ (range j) J₀,
      d.val.Nonconstant ∧ d.val.area form ≤ A ∧
      ∃ (c : ℕ → ℂ) (ε : ℕ → ℝ) (σ : ℕ → ℕ),
        StrictMono σ ∧ (∀ n, 0 < ε n) ∧ Tendsto c atTop (𝓝 z₀) ∧
        Tendsto ε atTop (𝓝 0) ∧
        Tendsto (fun m ↦ |ε (σ m)| * ((m : ℝ) + 1)) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ∫ q in boundaryAffine upper (c (σ m)).re (ε (σ m)) ''
          (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)), (u (σ m)).complexDensity q)
          atTop (𝓝 (d.val.area form)) ∧
        ∀ m, IsCompact (boundaryAffine upper (c (σ m)).re (ε (σ m)) ''
          (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)))) := by
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ (u n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth)
  have hzS : z₀ ∈ complexStrip :=
    isClosed_complexStrip.mem_of_tendsto hlim (Eventually.of_forall hz)
  obtain ⟨c, ε, R, hcS, hε, hc, hε₀, hR, -, hscale⟩ :=
    exists_normalized_strip_scales
      (fun n ↦ ((hf n).continuousOn_fderivWithin uniqueDiffOn_complexStrip (by simp)).norm)
      (fun _ _ _ ↦ norm_nonneg _) hz hzS hlim hblow
  obtain ⟨τ, hτ, hp | hl | ht⟩ := exists_strip_rescaling_trichotomy hcS hε hε₀
  · left
    have hs := exists_sphere_of_native_infinite_boundary_distances hω he he'
      (fun n ↦ u (τ n)) hH (hc.comp hτ.tendsto_atTop) hp.1 hp.2
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop)
      (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hA (τ n))
    rw [← hfixed, ← hz₀]
    exact hs
  · obtain ⟨b, hb, hl, -⟩ := hl
    have hi := im_eq_zero_of_finite_lower_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) hl
    have hu : upper = false := by
      cases upper with
      | false => rfl
      | true =>
        have hz₁ : z₀.im = 1 := hz₀
        linarith
    subst upper
    right
    obtain ⟨d, hdn, hda, σ, hσ, hr, hm, hcmp⟩ :=
      exists_disc_of_native_finite_boundary_distance hω he he' hL false hlabel hfixed
        (fun n ↦ u (τ n)) hH (fun n ↦ hcS (τ n)) (fun n ↦ hε (τ n))
        (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop) hb hl
        (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hA (τ n))
    exact ⟨d, hdn, hda, c, ε, τ ∘ σ, hτ.comp hσ, hε, hc, hε₀, hr, hm, hcmp⟩
  · obtain ⟨b, hb, ht, -⟩ := ht
    have hi := im_eq_one_of_finite_upper_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) ht
    have hu : upper = true := by
      cases upper with
      | false =>
        have hz₁ : z₀.im = 0 := hz₀
        linarith
      | true => rfl
    subst upper
    right
    obtain ⟨d, hdn, hda, σ, hσ, hr, hm, hcmp⟩ :=
      exists_disc_of_native_finite_boundary_distance hω he he' hL true hlabel hfixed
        (fun n ↦ u (τ n)) hH (fun n ↦ hcS (τ n)) (fun n ↦ hε (τ n))
        (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop) hb ht
        (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hA (τ n))
    exact ⟨d, hdn, hda, c, ε, τ ∘ σ, hτ.comp hσ, hε, hc, hε₀, hr, hm, hcmp⟩

end JainFirst.StripCompactness

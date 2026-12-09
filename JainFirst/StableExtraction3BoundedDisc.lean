module

public import JainFirst.StableExtraction3Source
public import JainFirst.StableExtraction3DiscRegularity
public import JainFirst.StableExtraction3Convergence
public import JainFirst.UniformEllipticDisc
public import JainFirst.Floer.MinimalDiscSimplicity
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# The bounded-gradient case of disc extraction

A global first-derivative bound gives extraction with no exceptional points.
The C¹ limit is smooth at the boundary, and convergence of total area makes it
nonconstant when the sequence area is positive. No removal theorem or
closedness assumption for the two-form is needed in this branch.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}

/-- The nonconstant embedded C¹ component required by stable extraction exists
in the bounded-gradient branch. The limit has the full positive sequence area
and the exceptional finite set can be empty. -/
theorem exists_nonconstant_disc_limit_of_bounded_derivatives
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    (hconv : Floer.StructuresConverge J J₀)
    (u : (n : ℕ) → Floer.HolomorphicDisc Iₘ (range j) (J n))
    {A : ℝ} (hA : 0 < A) (hu : ∀ n, (u n).val.area form = A)
    (hbd : ∃ B, ∀ n, ∀ z ∈ Floer.closedDisc,
      ‖fderivWithin ℝ (e ∘ (u n).val) Floer.closedDisc z‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (v : Floer.HolomorphicDisc Iₘ (range j) J₀),
      StrictMono σ ∧ v.val.Nonconstant ∧ v.val.area form = A ∧
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (σ n)).val) (e ∘ v.val)
        atTop Floer.closedDisc ∧
      TendstoLocallyUniformlyOn
        (fun n ↦ fderivWithin ℝ (e ∘ (u (σ n)).val) Floer.closedDisc)
        (fderivWithin ℝ (e ∘ v.val) Floer.closedDisc) atTop Floer.closedDisc := by
  have huniq : UniqueDiffOn ℝ Floer.closedDisc := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact nonempty_ball.2 one_pos)
  have hconv' (p : M) (y : E) (hy : y ∈ (extChartAt Iₘ p).target) :=
    hconv.tendstoContDiffAt_atTop 3 p hy
  obtain ⟨B, hB⟩ := hbd
  have hjet : ∀ {φ : ℕ → ℕ} {w : ℂ → W}, StrictMono φ →
      ContinuousOn w Floer.closedDisc → MapsTo w Floer.closedDisc (range e) →
      TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u (φ n)).val) w atTop Floer.closedDisc →
      EquicontinuousOn
        (fun n ↦ fderivWithin ℝ (e ∘ (u (φ n)).val) Floer.closedDisc) Floer.closedDisc := by
    intro φ w hφ hw hwM hlim
    have h := HigherConvergence.equicontinuousOn_embedded_fderivWithin_of_varying_discs
      (Z := ∅) he he' hL hJ₀
      (fun n ↦ (u (φ n)).val.smooth.of_le (by norm_num))
      (fun n ↦ (u (φ n)).cr_on_closedDisc) (fun n ↦ (u (φ n)).val.boundary)
      (fun p y hy ↦ tendstoContDiffAt_iff.2 fun k hk ↦
        ((hconv' p y hy).tendsto_iteratedFDeriv hk).comp
          (hφ.tendsto_atTop.prodMap tendsto_id))
      (by simpa using hw) (by simpa using hwM) (by simpa using hlim)
      (fun K _ hKS ↦ ⟨B, fun n z hz ↦ hB (φ n) z (hKS hz).1⟩)
    simpa using h
  obtain ⟨σ, v, hσ, hv, hval, hder, hcr⟩ :=
    exists_C1_subseq_of_closedSource_derivative_equicontinuity he he' isClosed_closedBall
      (convex_closedBall _ _) huniq
      (fun p y hy ↦ (hconv' p y hy).of_le (by decide : 0 ≤ 3))
      (fun n ↦ (u n).val.smooth.of_le (by norm_num))
      (fun n ↦ (u n).cr_on_closedDisc)
      (fun K _ hKS ↦ ⟨B, fun n z hz ↦ hB n z (hKS hz)⟩) hjet
  have hvL : MapsTo v Floer.discBoundary (range j) := by
    intro z hz
    have h := (isCompact_range (he.continuous.comp hL.isImmersion.contMDiff.continuous)).isClosed
      |>.mem_of_tendsto (hval.tendsto_at (sphere_subset_closedBall hz))
        (Eventually.of_forall fun n ↦ by
          obtain ⟨a, ha⟩ := (u (σ n)).val.boundary hz
          exact ⟨a, congrArg e ha⟩)
    obtain ⟨a, ha⟩ := h
    exact ⟨a, he.injective ha⟩
  have hvsm := contMDiffOn_closedDisc_of_contMDiffOn_one hL hJ₀ hv hcr hvL
  let d : Floer.HolomorphicDisc Iₘ (range j) J₀ :=
    ⟨⟨v, hvsm, hvL⟩, fun z hz ↦ by
      have hn : Floer.closedDisc ∈ 𝓝 z :=
        mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
      simpa only [mfderivWithin_of_mem_nhds hn] using hcr z (ball_subset_closedBall hz)⟩
  have harea := tendsto_setIntegral_areaDensity_of_embedded_C1 form he he' huniq huniq
    Subset.rfl (fun n ↦ (u (σ n)).val.smooth.of_le (by simp)) hv hval hder
    (isCompact_closedBall _ _) Subset.rfl
  change Tendsto (fun n ↦ (u (σ n)).val.area form) atTop (𝓝 (d.val.area form)) at harea
  have hdA : d.val.area form = A := tendsto_nhds_unique harea (by
    simpa only [hu] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ A) atTop (𝓝 A)))
  have hnc : d.val.Nonconstant := by
    by_contra hn
    have hzero := d.val.area_eq_zero_of_not_nonconstant (form := form) hn
    exact hA.ne' (hdA.symm.trans hzero)
  exact ⟨σ, d, hσ, hnc, hdA, hval, hder⟩

end JainFirst.StableExtraction

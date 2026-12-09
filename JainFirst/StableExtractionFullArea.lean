module

public import JainFirst.StableExtractionOscillation
public import JainFirst.Floer.Cards.MinimalDiscCompactnessEnergy
public import JainFirst.Floer.Cards.UniformDiscEnergyGap
public import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import JainFirst.CompactnessG3dDiscEstimate
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Full-area disc limits for varying almost complex structures

For a converging tame family and a compact embedded Lagrangian, the integrated disc
mean-value estimate supplies all constants in the full-area no-concentration argument.
Thus a continuous disc limit with compact-subset area convergence and full area is a
uniform limit, even when convergence was initially given only away from finitely many
nodes. The small image oscillation required by stable extraction follows at every node.

The existence of a smooth full-area limit, and compact-subset area convergence to it,
remain explicit premises. No stable-extraction theorem is assumed under another name.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StableExtraction

/-- On a compact metric space, an embedding detects uniform convergence. -/
theorem tendstoUniformlyOn_of_isEmbedding {X M W : Type*} [MetricSpace M] [CompactSpace M]
    [MetricSpace W] {e : M → W} (he : IsEmbedding e) {u : ℕ → X → M} {v : X → M}
    {S : Set X} (h : TendstoUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop S) :
    TendstoUniformlyOn u v atTop S := by
  have : CompactSpace (range e) :=
    isCompact_iff_compactSpace.1 (isCompact_range he.continuous)
  have hc := CompactSpace.uniformContinuous_of_continuous he.toHomeomorph.symm.continuous
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1 hc ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h δ hδ] with n hn x hx
  have hd : dist (⟨e (v x), mem_range_self _⟩ : range e)
      ⟨e (u n x), mem_range_self _⟩ < δ := hn x hx
  simpa only [Topology.IsEmbedding.toHomeomorph_symm_apply] using hδε hd

/-- Nonnegative sequence densities cannot have a filled limit with more area than their
limiting total area. Compact-subset integral convergence away from finitely many points
suffices; uniform convergence of densities at the points is unnecessary. -/
theorem integral_le_of_compact_area_convergence {e : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (Z : Finset ℂ) {A : ℝ} (he : ∀ n, IntegrableOn (e n) Floer.closedDisc)
    (hg : IntegrableOn g Floer.closedDisc)
    (hnonneg : ∀ n z, z ∈ Floer.closedDisc → 0 ≤ e n z)
    (hA : Tendsto (fun n ↦ ∫ z in Floer.closedDisc, e n z) atTop (𝓝 A))
    (hlim : ∀ K, IsCompact K → K ⊆ Floer.closedDisc \ (↑Z : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in K, e n z) atTop (𝓝 (∫ z in K, g z))) :
    (∫ z in Floer.closedDisc, g z) ≤ A := by
  let K (k : ℕ) := Floer.closedDisc \
    thickening (1 / ((k : ℝ) + 1)) (↑Z : Set ℂ)
  have hK (k : ℕ) : IsCompact (K k) := (isCompact_closedBall _ _).diff isOpen_thickening
  have hKZ (k : ℕ) : K k ⊆ Floer.closedDisc \ (↑Z : Set ℂ) :=
    sdiff_subset_sdiff_right (self_subset_thickening (by positivity) _)
  have hbound (k : ℕ) : (∫ z in K k, g z) ≤ A :=
    le_of_tendsto_of_tendsto' (hlim (K k) (hK k) (hKZ k)) hA (fun n ↦
      setIntegral_mono_set (he n)
        (ae_restrict_of_forall_mem measurableSet_closedBall (hnonneg n))
        (Eventually.of_forall sdiff_subset))
  exact le_of_tendsto (tendsto_integral_sdiff_thickening Z hg) (Eventually.of_forall hbound)

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate} {j : N → M}

omit [FiniteDimensional ℝ W] in
/-- Compact-subset area convergence to a full-area disc upgrades locally uniform value
convergence off finitely many points to uniform convergence on the closed disc. This uses
the proved manifold mean-value estimate; no node oscillation or derivative equicontinuity
is supplied as an extra premise. -/
theorem tendstoUniformlyOn_of_varying_discs_of_full_area
    {e : M → W} (he : IsEmbedding e) (he' : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hL : hform.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hJlim : Floer.StructuresConverge J J₀)
    (u : (n : ℕ) → Floer.HolomorphicDisc I (range j) (J n))
    (v : Floer.Disc I (range j)) (Z : Finset ℂ) {A : ℝ}
    (hA : Tendsto (fun n ↦ (u n).val.area form) atTop (𝓝 A))
    (hmin : A ≤ v.area form)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u n).val) (e ∘ v) atTop
      (Floer.closedDisc \ (↑Z : Set ℂ)))
    (harea : ∀ K, IsCompact K → K ⊆ Floer.closedDisc \ (↑Z : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form (u n).val Floer.closedDisc z)
        atTop (𝓝 (∫ z in K, boundaryAreaDensity form v Floer.closedDisc z))) :
    TendstoUniformlyOn (fun n ↦ (u n).val) v atTop Floer.closedDisc := by
  have hJT (p : OnePoint ℕ) : form.Tames (Floer.structureFamily J J₀ p) := by
    cases p with
    | infty => exact hJ₀
    | coe n => exact hJ n
  obtain ⟨η, hη, δ, hδ, B, hB, hmv⟩ :=
    exists_eventually_uniform_relativeBall_area_estimate_disc he he' hJT hL
      (fun x _ hz ↦ hJlim.tendstoContDiffAt 3 x hz)
  have hcoe : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) := by
    simpa only [coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
      using (OnePoint.tendsto_coe_infty (X := ℕ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hcoe.eventually hmv)
  let t (n : ℕ) := n + N₀
  have ht : Tendsto t atTop atTop := tendsto_add_atTop_nat N₀
  let f (n : ℕ) := e ∘ (u (t n)).val
  let a (n : ℕ) := boundaryAreaDensity form (u (t n)).val Floer.closedDisc
  let g := boundaryAreaDensity form v Floer.closedDisc
  have hf (n : ℕ) : ContDiffOn ℝ 1 (f n) Floer.closedDisc :=
    contMDiffOn_iff_contDiffOn.1 ((he'.of_le (by simp)).comp_contMDiffOn
      ((u (t n)).val.smooth.of_le (by simp)))
  have ha (n : ℕ) : IntegrableOn (a n) Floer.closedDisc :=
    (u (t n)).val.integrableOn_areaDensity
  have hnonneg (n : ℕ) (z : ℂ) (hz : z ∈ Floer.closedDisc) : 0 ≤ a n z :=
    (u (t n)).areaDensity_nonneg (hJ (t n)) hz
  have hAlim : Tendsto (fun n ↦ ∫ z in Floer.closedDisc, a n z) atTop (𝓝 A) := hA.comp ht
  have harea' (K : Set ℂ) (hK : IsCompact K)
      (hKZ : K ⊆ Floer.closedDisc \ (↑Z : Set ℂ)) :
      Tendsto (fun n ↦ ∫ z in K, a n z) atTop (𝓝 (∫ z in K, g z)) :=
    (harea K hK hKZ).comp ht
  obtain ⟨C, hC⟩ := exists_bound_fderivWithin_of_full_area hf Z ha
    v.integrableOn_areaDensity hnonneg hAlim hmin harea' hη hδ hB one_pos
    (fun n x hx r hr hmaps hsmall ↦
      (hN₀ (t n) (Nat.le_add_left _ _)) ((u (t n)).val.smooth.of_le (by norm_num)) hx hr.1
        (u (t n)).cr_on_closedDisc (u (t n)).val.boundary hmaps
        ((ha n).mono_set inter_subset_right) hsmall)
  have hconv' : TendstoLocallyUniformlyOn f (e ∘ v) atTop
      (Floer.closedDisc \ (↑Z : Set ℂ)) := by
    intro U hU x hx
    obtain ⟨V, hV, hev⟩ := hconv U hU x hx
    exact ⟨V, hV, ht.eventually hev⟩
  have hwhole := tendstoUniformlyOn_of_bound_fderivWithin
    (fun n ↦ (hf n).differentiableOn_one)
    (he.continuous.comp_continuousOn v.smooth.continuousOn) Z hconv' hC
  have hwhole' : TendstoUniformlyOn (fun n ↦ e ∘ (u n).val) (e ∘ v) atTop
      Floer.closedDisc := by
    intro U hU
    have h : ∀ᶠ n in Filter.map t atTop, ∀ z ∈ Floer.closedDisc,
        ((e ∘ v) z, (e ∘ (u n).val) z) ∈ U := hwhole U hU
    simpa only [t, map_add_atTop_eq_nat] using h
  exact tendstoUniformlyOn_of_isEmbedding he hwhole'

omit [CompactSpace M] in
/-- Uniform convergence to a continuous disc implies arbitrarily small eventual image
oscillation on a sufficiently small relative ball about any point, including every node. -/
theorem small_image_oscillation_of_tendstoUniformlyOn
    {u : ℕ → ℂ → M} {v : ℂ → M} (hv : ContinuousOn v Floer.closedDisc)
    (hconv : TendstoUniformlyOn u v atTop Floer.closedDisc)
    {z : ℂ} (hz : z ∈ Floer.closedDisc) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ x ∈ Floer.closedDisc ∩ ball z r,
      ∀ y ∈ Floer.closedDisc ∩ ball z r, dist (u n x) (u n y) < ε := by
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhdsWithin_iff.1 ((hv z hz).preimage_mem_nhdsWithin
    (ball_mem_nhds (v z) (by positivity : 0 < ε / 4)))
  refine ⟨r, hr, (Metric.tendstoUniformlyOn_iff.1 hconv (ε / 4) (by positivity)).mono ?_⟩
  intro n hn x hx y hy
  have hxv : dist (v x) (v z) < ε / 4 := hrv ⟨hx.2, hx.1⟩
  have hyv : dist (v y) (v z) < ε / 4 := hrv ⟨hy.2, hy.1⟩
  have h₁ := dist_triangle (u n x) (v x) (u n y)
  have h₂ := dist_triangle (v x) (v z) (u n y)
  have h₃ := dist_triangle (v z) (v y) (u n y)
  rw [dist_comm (v z) (v y)] at h₃
  rw [dist_comm (u n x) (v x)] at h₁
  linarith [hn x hx.1, hn y hy.1]

omit [FiniteDimensional ℝ W] in
/-- A nonconstant smooth local limit at the first positive disc area is a full-area
uniform limit and eventually represents the original relative class. The remaining
analytic premises are local value convergence and compact-subset area convergence. -/
theorem minimalDisc_limit_of_local_area_convergence
    {e : M → W} (he : IsEmbedding e) (he' : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hL : hform.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ∀ n, form.Tames (J n)) (hJ₀ : form.Tames J₀)
    (hJlim : Floer.StructuresConverge J J₀)
    (u : (n : ℕ) → Floer.HolomorphicDisc I (range j) (J n))
    (v : Floer.HolomorphicDisc I (range j) J₀) (Z : Finset ℂ) {A : ℝ}
    (hdisc : ∀ w : Floer.HolomorphicDisc I (range j) J₀,
      w.val.Nonconstant → A ≤ w.val.area form) (hv : v.val.Nonconstant)
    (hA : Tendsto (fun n ↦ (u n).val.area form) atTop (𝓝 A))
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ e ∘ (u n).val) (e ∘ v.val) atTop
      (Floer.closedDisc \ (↑Z : Set ℂ)))
    (harea : ∀ K, IsCompact K → K ⊆ Floer.closedDisc \ (↑Z : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form (u n).val Floer.closedDisc z)
        atTop (𝓝 (∫ z in K, boundaryAreaDensity form v.val Floer.closedDisc z))) :
    v.val.area form = A ∧
      TendstoUniformlyOn (fun n ↦ (u n).val) v.val atTop Floer.closedDisc ∧
      (∀ z ∈ Floer.closedDisc, ∀ ε > 0, ∃ r > 0, ∀ᶠ n in atTop,
        ∀ x ∈ Floer.closedDisc ∩ ball z r, ∀ y ∈ Floer.closedDisc ∩ ball z r,
          dist ((u n).val x) ((u n).val y) < ε) ∧
      ∀ᶠ n in atTop, (u n).val.relClass = v.val.relClass := by
  have hmin := hdisc v hv
  have harea_le : v.val.area form ≤ A :=
    integral_le_of_compact_area_convergence Z
      (fun n ↦ (u n).val.integrableOn_areaDensity) v.val.integrableOn_areaDensity
      (fun n z hz ↦ (u n).areaDensity_nonneg (hJ n) hz) hA harea
  have hwhole := tendstoUniformlyOn_of_varying_discs_of_full_area he he' hL hJ hJ₀
    hJlim u v.val Z hA hmin hconv harea
  refine ⟨le_antisymm harea_le hmin, hwhole, ?_, ?_⟩
  · exact fun z hz ε hε ↦
      small_image_oscillation_of_tendstoUniformlyOn v.val.smooth.continuousOn hwhole hz hε
  · apply Floer.Disc.eventually_relClass_eq_of_uniform_reparametrizations
      (f := fun _ ↦ Floer.DiscAutomorphism.refl) hL.isSmoothEmbedding
    simpa only [Floer.DiscAutomorphism.refl, comp_id] using hwhole

end JainFirst.StableExtraction

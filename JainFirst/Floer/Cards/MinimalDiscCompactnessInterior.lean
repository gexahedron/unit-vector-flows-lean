module

public import JainFirst.Floer.Cards.MinimalDiscCompactnessEnergy
import JainFirst.CompactnessG3bBootstrap
import JainFirst.CompactnessG3dDiscLimit
import JainFirst.Floer.Cards.UniformDiscEnergyGap

/-!
# Interior regularity of the finite-set disc limit

The manifold subsequence theorem provides a `C¹` solution away from the finite
concentration set. Its restriction to the open disc away from that set is smooth,
by the coordinate Cauchy–Riemann bootstrap.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A `C¹` pseudoholomorphic map on an open planar set is smooth. -/
theorem contMDiffOn_of_contMDiffOn_one_of_discEquation
    (J : SmoothAlmostComplexStructure I M) {U : Set ℂ} (hU : IsOpen U) {v : ℂ → M}
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I 1 v U)
    (hcr : ∀ z ∈ U, mfderiv 𝓘(ℝ, ℂ) I v z Complex.I =
      J (v z) (mfderiv 𝓘(ℝ, ℂ) I v z (1 : ℂ))) : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v U := by
  intro z hz
  let x := v z
  let χ := extChartAt I x
  let V := U ∩ v ⁻¹' χ.source
  have hopen : IsOpen χ.source := by simpa only [χ, extChartAt_source] using
    (chartAt H x).open_source
  have hV : IsOpen V := hv.continuousOn.isOpen_inter_preimage hU hopen
  have hzV : z ∈ V := ⟨hz, mem_extChartAt_source x⟩
  have hχ : ContMDiffOn I 𝓘(ℝ, E) 1 χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := x) (n := 1))
  have hmap : MapsTo (χ ∘ v) V χ.target := fun _ hw ↦ χ.map_source hw.2
  have hC₁ : ContDiffOn ℝ 1 (χ ∘ v) V := contMDiffOn_iff_contDiffOn.1
    (hχ.comp (hv.mono inter_subset_left) (fun _ hw ↦ hw.2))
  have hC : ContDiffOn ℝ ∞ (χ ∘ v) V :=
    contDiffOn_of_fderiv_apply_I_eq hV (isOpen_extChartAt_target x) (J.contDiffOn_inChart x)
      hC₁ hmap (fun w hw ↦ J.inChart_inChart x (hmap hw)) fun w hw ↦
      J.fderiv_extChartAt_comp_apply_eq_inChart x (hv.continuousOn.continuousAt (hU.mem_nhds hw.1))
        hw.2 (hcr w hw.1)
  have hr := (contMDiffOn_extChartAt_symm x).comp (contMDiffOn_iff_contDiffOn.2 hC) hmap
  have heq : v =ᶠ[𝓝 z] χ.symm ∘ (χ ∘ v) := by
    filter_upwards [hV.mem_nhds hzV] with w hw
    exact (χ.left_inv hw.2).symm
  exact ((hr.contMDiffAt (hV.mem_nhds hzV)).congr_of_eventuallyEq heq).contMDiffWithinAt

variable [CompactSpace M] {F H' N W : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {j : N → M}

/-- The sequence interface gives a disc limit smooth away from the exceptional points in
the interior. The explicit boundary hypothesis is equicontinuity of the embedded first
derivatives off the exceptional set, given locally uniform value convergence and derivative
bounds there. -/
theorem exists_disc_subseq_with_smooth_interior_of_boundary_equicontinuity
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ : ∀ m, form.Tames (J m)) (hJ₀ : form.Tames J₀) (hconv : StructuresConverge J J₀)
    {u : (m : ℕ) → HolomorphicDisc I (range j) (J m)} {A : ℝ}
    (hE : ∀ m, (u m).val.area form ≤ A)
    (hjet : ∀ {σ : ℕ → ℕ} {Z : Finset ℂ} {w : ℂ → W},
      StrictMono σ → ContinuousOn w (closedDisc \ ↑Z) → MapsTo w (closedDisc \ ↑Z) (range e) →
      TendstoLocallyUniformlyOn (fun m ↦ e ∘ (u (σ m)).val) w atTop (closedDisc \ ↑Z) →
      (∀ K, IsCompact K → K ⊆ closedDisc \ ↑Z → ∃ C, ∀ m, ∀ z ∈ K,
        ‖fderivWithin ℝ (e ∘ (u (σ m)).val) closedDisc z‖ ≤ C) →
      ∀ z ∈ discBoundary \ ↑Z, EquicontinuousWithinAt
        (fun m ↦ fderivWithin ℝ (e ∘ (u (σ m)).val) closedDisc) (closedDisc \ ↑Z) z) :
    ∃ (δ : ℝ) (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → M),
      0 < δ ∧ StrictMono σ ∧ ↑Z ⊆ closedDisc ∧ Z.card * δ ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ m in atTop,
        δ ≤ ∫ w in ball z r ∩ closedDisc, boundaryAreaDensity form (u (σ m)).val closedDisc w) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I 1 v (closedDisc \ ↑Z) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (openDisc \ ↑Z) ∧ MapsTo v (discBoundary \ ↑Z) (range j) ∧
      TendstoLocallyUniformlyOn (fun m ↦ e ∘ (u (σ m)).val) (e ∘ v) atTop (closedDisc \ ↑Z) ∧
      TendstoLocallyUniformlyOn (fun m ↦ fderivWithin ℝ (e ∘ (u (σ m)).val) closedDisc)
        (fderivWithin ℝ (e ∘ v) (closedDisc \ ↑Z)) atTop (closedDisc \ ↑Z) ∧
      ∀ z ∈ closedDisc \ (↑Z : Set ℂ), mfderivWithin 𝓘(ℝ, ℂ) I v (closedDisc \ ↑Z) z Complex.I =
        J₀ (v z) (mfderivWithin 𝓘(ℝ, ℂ) I v (closedDisc \ ↑Z) z (1 : ℂ)) := by
  have hJT (p : OnePoint ℕ) : form.Tames (structureFamily J J₀ p) := by
    cases p with
    | infty => simpa only [structureFamily_infty] using hJ₀
    | coe m => simpa only [structureFamily_coe] using hJ m
  obtain ⟨δ, hδ, hcompact⟩ :=
    exists_C1_subseq_off_finset_of_varying_discs_of_boundary_derivative_equicontinuity
      he he' hJT hL (fun x _ hz ↦ by
        simpa only [structureFamily_infty] using hconv.tendstoContDiffAt 3 x hz)
  simp only [structureFamily_coe, structureFamily_infty] at hcompact
  obtain ⟨σ, Z, v, hσ, hZ, hcard, hcost, hv₁, hvL, hcv, hcv', hcr⟩ :=
    hcompact (u := fun m ↦ (u m).val) (Emax := A)
      (fun m ↦ (u m).val.smooth.of_le (by norm_num)) (fun m ↦ (u m).cr_on_closedDisc)
      (fun m ↦ (u m).val.boundary) hE hjet
  refine ⟨δ, σ, Z, v, hδ, hσ, hZ, hcard, hcost, hv₁, ?_, hvL, hcv, hcv', hcr⟩
  let S := openDisc \ (↑Z : Set ℂ)
  have hS : IsOpen S := isOpen_ball.sdiff Z.finite_toSet.isClosed
  have hsub : S ⊆ closedDisc \ (↑Z : Set ℂ) := sdiff_subset_sdiff_left ball_subset_closedBall
  refine contMDiffOn_of_contMDiffOn_one_of_discEquation J₀ hS (hv₁.mono hsub) (fun z hz ↦ ?_)
  have h := hcr z (hsub hz)
  rwa [mfderivWithin_of_mem_nhds (mem_of_superset (hS.mem_nhds hz) hsub)] at h

end JainFirst.Floer

module

public import JainFirst.StripBubble4BoundaryJets
public import JainFirst.StripBubble4Regularity
public import JainFirst.StripBubble3Boundary
public import JainFirst.StripBubbleFreezing
import all Mathlib.Analysis.Complex.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.ReImTopology

import all JainFirst.LagrangianBoundaryEnergy

import Mathlib.Analysis.Complex.Convex

import all JainFirst.StripBubble3Boundary

/-!
# Higher convergence at closed Lagrangian edges

Local embedded gradient bounds and value convergence give convergence of every
canonical within jet near a real edge point. The index sequence is unchanged.
The native adapter supplies the equation and coefficients from actual strips
and requires the prescribed structure only at the boundary time.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

set_option backward.isDefEq.respectTransparency false

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Value convergence and compact embedded gradient bounds imply same-sequence
smoothness of the limit and convergence of every canonical jet near a closed edge.
No smoothness of the limiting map or bounds on higher derivatives are assumed. -/
theorem higher_convergence_at_halfPlane_edge
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j)
    {J : ℕ → ℂ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) (hx₀ : x.im = 0)
    {u : ℕ → ℂ → M} {v : ℂ → M} (p : M) (hp : v x ∈ (extChartAt Iₘ p).source)
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (u n) (boundaryHalfPlane ∩ Ω))
    (hCR : ∀ n, ∀ z ∈ boundaryHalfPlane ∩ Ω,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z I =
        J n z (u n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ n, ∀ z ∈ Ω, z.im = 0 → u n z ∈ range j)
    (hfixed : ∀ n, ∀ z ∈ Ω, z.im = 0 → J n z = J₀)
    (hA : ∀ n, ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J n q.1).inChart p q.2)
      (univ ×ˢ (extChartAt Iₘ p).target))
    {Jlim : ℂ → SmoothAlmostComplexStructure Iₘ M}
    (hAlim : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (Jlim q.1).inChart p q.2)
      (univ ×ˢ (extChartAt Iₘ p).target))
    (hconv : ∀ k : ℕ, ∀ q ∈ univ ×ˢ (extChartAt Iₘ p).target,
      TendstoContDiffAt ℝ k (fun n (q : ℂ × E) ↦ (J n q.1).inChart p q.2)
        (fun q : ℂ × E ↦ (Jlim q.1).inChart p q.2) atTop q)
    (hbd : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane ∩ Ω → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) boundaryHalfPlane z‖ ≤ C)
    (hv : ContinuousOn v (boundaryHalfPlane ∩ Ω))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop
      (boundaryHalfPlane ∩ Ω)) :
    ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ v (boundaryHalfPlane ∩ ball x r) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ u n) boundaryHalfPlane)
      (iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ v) boundaryHalfPlane) atTop
      (boundaryHalfPlane ∩ ball x r) := by
  let HP := boundaryHalfPlane
  let S := HP ∩ Ω
  have hxS : x ∈ S := ⟨hx₀.ge, hx⟩
  have hjoint := tendsto_values_of_tendstoLocallyUniformlyOn hxS hval
    ((he.continuous.comp_continuousOn hv) x hxS)
  have hvM := he.isInducing.tendsto_nhds_iff.2 hjoint
  obtain ⟨a, ha⟩ := (isCompact_range hL.isImmersion.contMDiff.continuous).isClosed
    |>.mem_of_tendsto (he.isInducing.tendsto_nhds_iff.2 (hval.tendsto_at hxS))
      (Eventually.of_forall fun n ↦ huL n x hx hx₀)
  obtain ⟨rb, hrb, hb⟩ := exists_local_domain_halfPlane_jets_of_embedded_gradient
    he he' hL hJ₀ hΩ hx hx₀ a p (ha.symm ▸ hp) hu hCR huL hfixed hA hAlim hconv hbd
    (by simpa only [Function.comp_apply, S, HP, ha] using hjoint)
  obtain ⟨rc, hrc, hc⟩ := exists_eventual_smooth_chart_window hp hu hvM
  obtain ⟨ro, hro, hroΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  obtain ⟨rv, hrv, hrvχ⟩ := Metric.mem_nhdsWithin_iff.1
    ((hv x hxS) ((isOpen_extChartAt_source p).mem_nhds hp))
  let r := min rb (min rc (min ro rv)) / 2
  have hr : 0 < r := half_pos (lt_min hrb (lt_min hrc (lt_min hro hrv)))
  have hrb' : r < rb := (half_lt_self (lt_min hrb (lt_min hrc (lt_min hro hrv))))
    |>.trans_le (min_le_left _ _)
  have hrc' : r < rc := (half_lt_self (lt_min hrb (lt_min hrc (lt_min hro hrv))))
    |>.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hro' : r < ro := (half_lt_self (lt_min hrb (lt_min hrc (lt_min hro hrv))))
    |>.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrv' : r < rv := (half_lt_self (lt_min hrb (lt_min hrc (lt_min hro hrv))))
    |>.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let U := ball x r
  have hUS : HP ∩ U ⊆ S := fun z hz ↦
    ⟨hz.1, hroΩ (ball_subset_ball hro'.le hz.2)⟩
  have hvχ (z : ℂ) (hz : z ∈ HP ∩ U) : v z ∈ (extChartAt Iₘ p).source :=
    hrvχ ⟨ball_subset_ball hrv'.le hz.2, hUS hz⟩
  have hsm : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (extChartAt Iₘ p ∘ u n) (HP ∩ U) :=
    hc.mono fun n hn ↦ hn.2.mono (fun z hz ↦
      ⟨hUS hz, ball_subset_ball hrc'.le hz.2⟩)
  have hpoint (z : ℂ) (hz : z ∈ HP ∩ U) : Tendsto
      (fun n ↦ extChartAt Iₘ p (u n z)) atTop (𝓝 (extChartAt Iₘ p (v z))) :=
    ((continuousOn_extChartAt p).continuousAt
      ((isOpen_extChartAt_source p).mem_nhds (hvχ z hz))).tendsto.comp
        (he.isInducing.tendsto_nhds_iff.2 (hval.tendsto_at (hUS hz)))
  have hsmLocal (y : ℂ) (hy : y ∈ HP ∩ U) : ∃ s > 0, ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (extChartAt Iₘ p ∘ u n) (HP ∩ ball y s) := by
    obtain ⟨s, hs, hsy⟩ := Metric.isOpen_iff.1 isOpen_ball y hy.2
    exact ⟨s, hs, hsm.mono fun n hn ↦ hn.mono
      (inter_subset_inter_right _ hsy)⟩
  have hbdLocal (y : ℂ) (hy : y ∈ HP ∩ U) : ∃ s > 0, ∀ k : ℕ, ∃ B,
      ∀ᶠ n in atTop, ∀ z ∈ HP ∩ closedBall y s,
        ‖iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ u n) HP z‖ ≤ B := by
    obtain ⟨s, hs, hsy⟩ := Metric.isOpen_iff.1 isOpen_ball y hy.2
    refine ⟨s / 2, half_pos hs, fun k ↦ ?_⟩
    obtain ⟨B, hB⟩ := hb k
    exact ⟨B, hB.mono fun n hn z hz ↦ hn z ⟨hz.1,
      closedBall_subset_closedBall hrb'.le
        (ball_subset_closedBall (hsy (closedBall_subset_ball (half_lt_self hs) hz.2)))⟩⟩
  have hHP : IsClosed HP := isClosed_le continuous_const continuous_im
  have hthick : HP ⊆ closure (interior HP) := by
    simpa only [HP, boundaryHalfPlane, univ_inter] using
      subset_closure_interior_inter_setOf_im_nonneg isOpen_univ
  have hreg := contDiffOn_of_local_within_jet_bounds hHP (convex_halfSpace_im_ge 0)
    (uniqueDiffOn_setOfPred_le_im 0) hthick isOpen_ball hpoint hsmLocal hbdLocal
  have hvm := (contMDiffOn_extChartAt_symm (I := Iₘ) (n := ∞) p).comp
    (contMDiffOn_iff_contDiffOn.2 hreg)
    (fun z hz ↦ (extChartAt Iₘ p).map_source (hvχ z hz))
  refine ⟨r, hr, hvm.congr (fun z hz ↦ ((extChartAt Iₘ p).left_inv (hvχ z hz)).symm), ?_⟩
  exact tendstoLocallyUniformlyOn_iteratedFDerivWithin_of_local_bounds hHP
    (convex_halfSpace_im_ge 0) (uniqueDiffOn_setOfPred_le_im 0) hthick isOpen_ball
    hpoint hsmLocal hbdLocal

/-- The native closed-edge adapter. The equation, boundary trace and all
coefficient hypotheses are proved from zero-Hamiltonian strips. Only native
value convergence and compact first-derivative bounds remain analytic inputs.
Both edges use holomorphic coordinates and the same within-jet conclusion. -/
theorem higher_convergence_native_closed_edge
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j)
    {D : Floer.StripData form} {L₀ L₁ : Set M}
    {input output : Floer.HamiltonianChord D L₀ L₁}
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t y, D.hamiltonian (t, y) = 0)
    (upper : Bool) (hlabel : (if upper then L₁ else L₀) = range j)
    {J₀ : SmoothAlmostComplexStructure Iₘ M}
    (hfixed : D.complexStructure.freezeSmooth (if upper then 1 else 0) = J₀)
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hm : MapsTo (StripCompactness.boundaryAffine upper 0 1)
      (boundaryHalfPlane ∩ Ω) StripCompactness.complexStrip)
    {x : ℂ} (hx : x ∈ Ω) (hx₀ : x.im = 0) {v : ℂ → M}
    (p : M) (hp : v x ∈ (extChartAt Iₘ p).source)
    (hv : ContinuousOn v (boundaryHalfPlane ∩ Ω))
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ (u n).complexMap ∘ StripCompactness.boundaryAffine upper 0 1)
      (e ∘ v) atTop (boundaryHalfPlane ∩ Ω))
    (hbd : ∀ K, IsCompact K → K ⊆ boundaryHalfPlane ∩ Ω → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) StripCompactness.complexStrip
        (StripCompactness.boundaryAffine upper 0 1 z)‖ ≤ C) :
    ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ v (boundaryHalfPlane ∩ ball x r) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt Iₘ p ∘ (u n).complexMap ∘ StripCompactness.boundaryAffine upper 0 1)
          boundaryHalfPlane)
      (iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ v) boundaryHalfPlane) atTop
      (boundaryHalfPlane ∩ ball x r) := by
  let g := StripCompactness.boundaryAffine upper 0 1
  let J (z : ℂ) := D.complexStructure.freezeSmooth (g z).im
  have hg : ContDiff ℝ ∞ g := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + I - (1 : ℂ) * z)
      fun_prop
  have hJ₀ : form.Tames J₀ := by
    rw [← hfixed, SmoothTwoForm.tames_iff]
    intro y a ha
    change 0 < form.eval₂ y a ((D.complexStructure.freezeSmooth
      (if upper then 1 else 0)).toEndomorphism y a)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact D.tame _ y a ha
  have hA : ContDiffOn ℝ ∞ (fun q : ℂ × E ↦ (J q.1).inChart p q.2)
      (univ ×ˢ (extChartAt Iₘ p).target) := by
    have hc : ContDiff ℝ ∞ (fun q : ℂ × E ↦ ((g q.1).im, q.2)) :=
      (Complex.imCLM.contDiff.comp (hg.comp contDiff_fst)).prodMk contDiff_snd
    simpa only [J, ← StripCompactness.native_structure_inChart_eq_frozen,
      Function.comp_def] using
      (StripCompactness.contDiffOn_native_structure_inChart D p).comp hc.contDiffOn
        (fun _ (hq : _ ∈ univ ×ˢ (extChartAt Iₘ p).target) ↦ ⟨mem_univ _, hq.2⟩)
  have hS : UniqueDiffOn ℝ (boundaryHalfPlane ∩ Ω) :=
    (uniqueDiffOn_setOfPred_le_im 0).inter hΩ
  apply higher_convergence_at_halfPlane_edge (Jlim := J) he he' hL hJ₀ hΩ hx hx₀ p hp
    (fun n ↦ (u n).complexMap_smooth.comp hg.contMDiff.contMDiffOn hm)
    (fun n z hz ↦ ?_) (fun n z _ hz ↦ ?_) (fun n z _ hz ↦ ?_)
    (fun _ ↦ hA) hA (fun k q hq ↦ ?_) (fun K hK hKS ↦ ?_) hv hval
  · have h := (u n).complexMap_comp_equationWithin hH hz (hS z hz) hm
      (StripCompactness.hasDerivAt_boundaryAffine upper 0 1 z).differentiableAt
    simpa only [mfderivWithin_inter (hΩ.mem_nhds hz.2)] using h
  · rw [← hlabel]
    exact (u n).boundaryAffine_boundary upper 0 1 hz
  · have ht : (g z).im = if upper then 1 else 0 := by
      cases upper <;> simp [g, StripCompactness.boundaryAffine, hz]
    simpa only [J, ht] using hfixed
  · have h := hA.contDiffAt ((isOpen_univ.prod (isOpen_extChartAt_target p)).mem_nhds hq)
    exact (h.of_le (by simp : (k : ℕ∞ω) ≤ ∞)).tendstoContDiffAt_const
  · obtain ⟨C, hC⟩ := hbd K hK hKS
    refine ⟨C, fun n z hz ↦ ?_⟩
    have h := (u n).norm_boundaryAffine_derivative (he'.contMDiff.of_le (by simp))
      upper 0 1 (hKS hz) (hS z (hKS hz)) hm
    rw [fderivWithin_inter (hΩ.mem_nhds (hKS hz).2), abs_one, one_mul] at h
    exact h.trans_le (hC n z hz)

end JainFirst.HigherConvergence

module

public import JainFirst.HomogeneousStripClosedLimit
import all Mathlib.Analysis.Complex.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.ReImTopology
import all JainFirst.LagrangianBoundaryEnergy
import Mathlib.Analysis.Complex.Convex
import all JainFirst.StripBubble3Boundary
import all JainFirst.StripBubble2Higher
import all JainFirst.StripCompactnessRescaling
import all JainFirst.HomogeneousStripClosedLimit

/-!
# Edge regularity of strip limits for closed labels

Package P5a (first half) of `research/agents/cross_block_bubbles/compactness/PLAN.md`.

Confined copies of `StripBubble4ClosedEdge:48,151`, `HomogeneousStripEdgeJets:41` and
`HomogeneousStripClosedLimit:170`. The only use of compactness in these proofs is the closedness of the label
`range j`, obtained in the base from `[CompactSpace N]` (`StripBubble4ClosedEdge:86`). Here `[CompactSpace N]` is
removed and `IsClosed (range j)` (respectively `IsClosed L₀`, `IsClosed L₁`) is a hypothesis. The target is not
assumed compact in the base either, and no compact region `K` is involved.

The proofs are the base proofs; the only changed line is the closedness of the label.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.HigherConvergence JainFirst.Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

local notation "Iℂ" => 𝓘(ℝ, ℂ)

section HalfPlane

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `StripBubble4ClosedEdge:48` with `[CompactSpace N]` replaced by `IsClosed (range j)`: value convergence and
compact embedded gradient bounds imply same-sequence smoothness of the limit and convergence of every canonical jet
near a closed edge. -/
theorem higher_convergence_at_halfPlane_edge_closedLabels
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j) (hC : IsClosed (range j))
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
    (hbd : ∀ K', IsCompact K' → K' ⊆ boundaryHalfPlane ∩ Ω → ∃ C, ∀ n, ∀ z ∈ K',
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
  -- the only change from the base proof: the label is closed by hypothesis
  obtain ⟨a, ha⟩ := hC.mem_of_tendsto (he.isInducing.tendsto_nhds_iff.2 (hval.tendsto_at hxS))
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

/-- `StripBubble4ClosedEdge:151` with `[CompactSpace N]` replaced by `IsClosed (range j)`: the native closed-edge
adapter for zero-Hamiltonian strips. -/
theorem higher_convergence_native_closed_edge_closedLabels
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {j : N → M}
    (hL : hω.IsLagrangianEmbedding I' j) (hC : IsClosed (range j))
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
    (hbd : ∀ K', IsCompact K' → K' ⊆ boundaryHalfPlane ∩ Ω → ∃ C, ∀ n, ∀ z ∈ K',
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
  apply higher_convergence_at_halfPlane_edge_closedLabels (Jlim := J) he he' hL hC hJ₀ hΩ hx hx₀ p hp
    (fun n ↦ (u n).complexMap_smooth.comp hg.contMDiff.contMDiffOn hm)
    (fun n z hz ↦ ?_) (fun n z _ hz ↦ ?_) (fun n z _ hz ↦ ?_)
    (fun _ ↦ hA) hA (fun k q hq ↦ ?_) (fun K' hK' hKS ↦ ?_) hv hval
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
  · obtain ⟨C, hC'⟩ := hbd K' hK' hKS
    refine ⟨C, fun n z hz ↦ ?_⟩
    have h := (u n).norm_boundaryAffine_derivative (he'.contMDiff.of_le (by simp))
      upper 0 1 (hKS hz) (hS z (hKS hz)) hm
    rw [fderivWithin_inter (hΩ.mem_nhds (hKS hz).2), abs_one, one_mul] at h
    exact h.trans_le (hC' n z hz)

end HalfPlane

section Homogeneous

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {j : N → M}
  {D : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- `HomogeneousStripEdgeJets:41` with `[CompactSpace N]` replaced by `IsClosed (range j)`: given the same finite
concentration subsequence, the closed boundary charts converge in all within derivatives. -/
theorem higher_convergence_homogeneous_closed_edge_closedLabels
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hL : hω.IsLagrangianEmbedding I' j) (hC : IsClosed (range j))
    (u : ℕ → Strip D input output) (hH : ∀ t y, D.hamiltonian (t, y) = 0)
    (Z : Finset ℂ) (v : ℂ → M)
    (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ ↑Z))
    (hgrad : ∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K',
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    (upper : Bool) (hlabel : (if upper then L₁ else L₀) = range j)
    (x : ℂ) (hx₀ : x.im = 0) (hx : boundaryAffine upper 0 1 x ∈ complexStrip \ ↑Z)
    (p : M) (hp : v (boundaryAffine upper 0 1 x) ∈ (extChartAt I p).source) :
    ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℂ) I ∞
      (v ∘ boundaryAffine upper 0 1) (boundaryHalfPlane ∩ ball x r) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt I p ∘ (u n).complexMap ∘ boundaryAffine upper 0 1) boundaryHalfPlane)
        (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ boundaryAffine upper 0 1) boundaryHalfPlane)
        atTop (boundaryHalfPlane ∩ ball x r) := by
  let g := boundaryAffine upper 0 1
  have hg : ContDiff ℝ ∞ g := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + Complex.I - (1 : ℂ) * z)
      fun_prop
  let Ω := (g ⁻¹' (Z : Set ℂ)ᶜ) ∩ {z : ℂ | z.im < 1 / 2}
  have hΩ : IsOpen Ω :=
    (Z.finite_toSet.isClosed.isOpen_compl.preimage hg.continuous).inter
      (isOpen_lt continuous_im continuous_const)
  have hxΩ : x ∈ Ω := ⟨hx.2, by change x.im < 1 / 2; rw [hx₀]; norm_num⟩
  have hm : MapsTo g (boundaryHalfPlane ∩ Ω) (complexStrip \ (Z : Set ℂ)) := by
    intro z hz
    refine ⟨?_, hz.2.1⟩
    have h₀ : 0 ≤ z.im := hz.1
    have h₁ : z.im < 1 / 2 := hz.2.2
    cases upper
    · simpa [g, boundaryAffine, complexStrip] using And.intro h₀ (by linarith : z.im ≤ 1)
    · have hz' : 1 - z.im ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
      simpa [g, boundaryAffine, complexStrip] using hz'
  have hve : ContinuousOn (v ∘ g) (boundaryHalfPlane ∩ Ω) :=
    hv.comp hg.continuous.continuousOn hm
  have hvale := (he.uniformContinuous.comp_tendstoLocallyUniformlyOn
    hval).comp g hm hg.continuous.continuousOn
  have hb (K' : Set ℂ) (hK' : IsCompact K') (hKS : K' ⊆ boundaryHalfPlane ∩ Ω) :
      ∃ C, ∀ n, ∀ z ∈ K',
        ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (g z)‖ ≤ C := by
    obtain ⟨C, hC'⟩ := hgrad (g '' K') (hK'.image hg.continuous)
      (fun _ ⟨z, hz, he⟩ ↦ he ▸ hm (hKS hz))
    exact ⟨C, fun n z hz ↦ hC' n (g z) (mem_image_of_mem g hz)⟩
  exact higher_convergence_native_closed_edge_closedLabels he.isEmbedding he' hL hC u hH
    upper hlabel rfl hΩ (fun _ hz ↦ (hm hz).1) hxΩ hx₀ p hp hve hvale hb

end Homogeneous

section ClosedLimit

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form}
  {W F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- `HomogeneousStripClosedLimit:170` with `[CompactSpace N₀] [CompactSpace N₁]` removed and closed labels
`IsClosed L₀`, `IsClosed L₁` added: smoothness on the full punctured closed strip, the actual within equation there,
and all canonical interior jets for the original single sequence. -/
theorem homogeneousStrip_limit_closed_smooth_closedLabels
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsNondegenerate) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    (Z : Finset ℂ) {v : ℂ → M}
    (hv : ContinuousOn v (complexStrip \ (Z : Set ℂ)))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ (Z : Set ℂ)))
    (hgrad : ∀ K', IsCompact K' → K' ⊆ complexStrip \ (Z : Set ℂ) → ∃ C, ∀ n, ∀ z ∈ K',
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C) :
    let S := complexStrip \ (Z : Set ℂ)
    let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)
    ContMDiffOn Iℂ I ∞ v S ∧
    (∀ z ∈ S, mfderivWithin Iℂ I v S z Complex.I =
      D.complexStructure.freezeSmooth z.im (v z)
        (mfderivWithin Iℂ I v S z (1 : ℂ))) ∧
    (∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ (u n).complexMap))
      (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop (Ω ∩ v ⁻¹' (extChartAt I p).source)) := by
  dsimp only
  have hC₀' : IsClosed (range j₀) := hL₀ ▸ hC₀
  have hC₁' : IsClosed (range j₁) := hL₁ ▸ hC₁
  let S := complexStrip \ (Z : Set ℂ)
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  let Ω := U \ (Z : Set ℂ)
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hΩ : IsOpen Ω := hU.sdiff Z.finite_toSet.isClosed
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hΩS : Ω ⊆ S := fun _ hz ↦ ⟨hUS hz.1, hz.2⟩
  have hvalΩ := hval.mono hΩS
  have hb (K' : Set ℂ) (hK' : IsCompact K') (hKΩ : K' ⊆ Ω) :
      ∃ C, ∀ n, ∀ z ∈ K', ‖fderiv ℝ (e ∘ (u n).complexMap) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgrad K' hK' (hKΩ.trans hΩS)
    refine ⟨C, fun n z hz ↦ ?_⟩
    simpa only [fderivWithin_of_mem_nhds
      (mem_of_superset (hU.mem_nhds (hKΩ hz).1) hUS)] using hC n z hz
  obtain ⟨hint, hjets⟩ := higher_convergence_native_interior_timeDependent he.isEmbedding he' u hH
    hΩ (fun _ hz ↦ hz.1) (hv.mono hΩS) hvalΩ hb
  have hsm : ContMDiffOn Iℂ I ∞ v S := by
    intro z hz
    have hzS : z.im ∈ Icc (0 : ℝ) 1 := hz.1
    by_cases hz₀ : z.im = 0
    · let x := boundaryAffine false 0 1 z
      have hx₀ : x.im = 0 := (closedLimit_edge_im false z).trans hz₀
      have hxz := closedLimit_edge_involutive false z
      have hxS : boundaryAffine false 0 1 x ∈ S := hxz.symm ▸ hz
      obtain ⟨r, hr, hs, _⟩ := higher_convergence_homogeneous_closed_edge_closedLabels he he' hj₀ hC₀'
        u hH Z v hv hval hgrad false hL₀ x hx₀ hxS _ (mem_extChartAt_source _)
      exact closedLimit_edge_smooth sdiff_subset false hr hz hs
    by_cases hz₁ : z.im = 1
    · let x := boundaryAffine true 0 1 z
      have hx₀ : x.im = 0 := by simp [x, closedLimit_edge_im, hz₁]
      have hxz := closedLimit_edge_involutive true z
      have hxS : boundaryAffine true 0 1 x ∈ S := hxz.symm ▸ hz
      obtain ⟨r, hr, hs, _⟩ := higher_convergence_homogeneous_closed_edge_closedLabels he he' hj₁ hC₁'
        u hH Z v hv hval hgrad true hL₁ x hx₀ hxS _ (mem_extChartAt_source _)
      exact closedLimit_edge_smooth sdiff_subset true hr hz hs
    have hzΩ : z ∈ Ω := ⟨⟨lt_of_le_of_ne hzS.1 (Ne.symm hz₀), lt_of_le_of_ne hzS.2 hz₁⟩, hz.2⟩
    exact (hint.contMDiffAt (hΩ.mem_nhds hzΩ)).contMDiffWithinAt
  exact ⟨hsm, homogeneousStrip_equationWithin_of_interior Z hsm
    (fun z hz ↦ homogeneousStrip_limit_equation u hH hΩ (fun _ hw ↦ hw.1)
      hint hvalΩ (fun p ↦ hjets p 1) hz), hjets⟩

end ClosedLimit

end JainFirst.Unconditional.CrossBlock.Confined

module

public import JainFirst.StripBubble4Area
public import JainFirst.StripBubbleFreezing
public import JainFirst.StripBubble4Native
public import JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneLimit
public import JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneDisc
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubble3NativePlane
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Analysis.Complex.Basic

import TauCeti.Analysis.Calculus.TangentCone.Basic

import all JainFirst.LagrangianBoundaryEnergy

import all JainFirst.StripBubble3Boundary

/-!
# Confined local disc bubbles

Package P4 (second half) of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`). Copies of

* `exists_disc_of_native_boundary_rescaling` (`JainFirst/StripBubble4Native.lean`), and
* `exists_disc_of_native_finite_boundary_distance` (`JainFirst/StripBubble4Rescaling.lean`)

for strips with values in a compact set `K` of a target which need not be compact, and a Lagrangian label with
closed range whose carrier need not be compact.

The proofs are the compact-target proofs with two calls replaced: the half-plane limit is the confined one
(`exists_smooth_halfPlane_limit_of_exhausting_derivative_bounds_confined`, package P4), whose limit takes its
values in `K`, and the disc compactification is the confined one
(`exists_holomorphicDisc_of_finite_area_halfPlane_confined`, package P3), which takes a closed label and returns a
disc with values in `K`.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- **Confined native boundary disc.** Copy of `exists_disc_of_native_boundary_rescaling` for strips with values
in a compact set `K` of a target which need not be compact, and a label with closed range. Positive shrinking
native boundary scales with compact normalized gradient bounds and a converging nonzero normalization point
produce an actual nonconstant `J₀` disc of area at most the native energy budget, with values in `K`. -/
theorem exists_disc_of_native_boundary_rescaling_confined
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j : N → M}
    (hL : hω.2.IsLagrangianEmbedding I' j) (hC : IsClosed (range j)) (upper : Bool)
    (hlabel : (if upper then L₁ else L₀) = range j)
    {J₀ : SmoothAlmostComplexStructure I M}
    (hfixed : D.complexStructure.freezeSmooth (if upper then 1 else 0) = J₀)
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    (huK : ∀ n, range (u n).map ⊆ K)
    {s ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ∀ z ∈ boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 2),
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip
          (boundaryAffine upper (s n) (ε n) z)‖ ≤ C)
    {p : ℕ → ℂ} {p₀ : ℂ} (hp : ∀ n, p n ∈ boundaryHalfPlane)
    (hp₀ : p₀ ∈ boundaryHalfPlane) (hplim : Tendsto p atTop (𝓝 p₀))
    (hnorm : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip
        (boundaryAffine upper (s n) (ε n) (p n))‖ = 1)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ d : Floer.HolomorphicDisc I (range j) J₀,
      d.val.Nonconstant ∧ d.val.area form ≤ A ∧ MapsTo d.val (closedBall 0 1) K ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun m ↦ |ε (σ m)| * ((m : ℝ) + 1)) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ∫ z in boundaryAffine upper (s (σ m)) (ε (σ m)) ''
          (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)), (u (σ m)).complexDensity z)
          atTop (𝓝 (d.val.area form)) ∧
        ∀ m, IsCompact (boundaryAffine upper (s (σ m)) (ε (σ m)) ''
          (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1))) := by
  let g (n : ℕ) := boundaryAffine upper (s n) (ε n)
  let w (n : ℕ) := (u n).complexMap ∘ g n
  let J (n : ℕ) (z : ℂ) := D.complexStructure.freezeSmooth (g n z).im
  have hJ₀ : form.Tames J₀ := by
    rw [← hfixed, SmoothTwoForm.tames_iff]
    intro x v hv
    change 0 < form.eval₂ x v ((D.complexStructure.freezeSmooth
      (if upper then 1 else 0)).toEndomorphism x v)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact D.tame _ x v hv
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (s n : ℂ) + (ε n : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (s n : ℂ) + Complex.I - (ε n : ℂ) * z)
      fun_prop
  have hAs (n : ℕ) (q : M) : ContDiffOn ℝ ∞
      (fun a : ℂ × E ↦ (J n a.1).inChart q a.2)
      (univ ×ˢ (extChartAt I q).target) := by
    have hc : ContDiff ℝ ∞ (fun a : ℂ × E ↦ ((g n a.1).im, a.2)) :=
      (Complex.imCLM.contDiff.comp ((hg n).comp contDiff_fst)).prodMk contDiff_snd
    simpa only [J, ← native_structure_inChart_eq_frozen, Function.comp_def] using
      (contDiffOn_native_structure_inChart D q).comp hc.contDiffOn
        (fun _ (ha : _ ∈ univ ×ˢ (extChartAt I q).target) ↦ ⟨mem_univ _, ha.2⟩)
  have hAc (q : M) (k : ℕ) (a : ℂ × E)
      (ha : a ∈ univ ×ˢ (extChartAt I q).target) :
      TendstoContDiffAt ℝ k (fun n (a : ℂ × E) ↦ (J n a.1).inChart q a.2)
        (fun a : ℂ × E ↦ J₀.inChart q a.2) atTop a := by
    have heps : Tendsto (fun n ↦ if upper then -ε n else ε n) atTop (𝓝 0) := by
      cases upper
      · exact hε₀
      · simpa using hε₀.neg
    have h := tendstoContDiffAt_native_boundary_structure_rescaling D hfixed
      tendsto_const_nhds heps q k a ha.2
    cases upper <;> simpa [J, g, boundaryAffine, mul_im, neg_mul, sub_eq_add_neg,
      ← native_structure_inChart_eq_frozen] using h
  have hreal (n : ℕ) (z : ℂ) (hz : z.im = 0) : J n z = J₀ := by
    have ht : (g n z).im = if upper then 1 else 0 := by
      cases upper <;> simp [g, boundaryAffine, hz]
    simpa only [J, ht] using hfixed
  have htrace (n : ℕ) (z : ℂ) (hz : z.im = 0) : w n z ∈ range j := by
    rw [← hlabel]
    exact (u n).boundaryAffine_boundary upper (s n) (ε n) hz
  have hlocal (m : ℕ) : ∃ C, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (w n)
        (boundaryHalfPlane ∩ ball 0 ((m : ℝ) + 2)) ∧
      ∀ z ∈ boundaryHalfPlane ∩ ball 0 ((m : ℝ) + 2),
        mfderivWithin 𝓘(ℝ, ℂ) I (w n) boundaryHalfPlane z Complex.I =
          J n z (w n z) (mfderivWithin 𝓘(ℝ, ℂ) I (w n) boundaryHalfPlane z (1 : ℂ)) ∧
        ‖fderivWithin ℝ (e ∘ w n) boundaryHalfPlane z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hbound m
    refine ⟨C, ?_⟩
    have hsmall : ∀ᶠ n in atTop, ε n * ((m : ℝ) + 2) ≤ 1 := by
      have ht : Tendsto (fun n ↦ ε n * ((m : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using hε₀.mul_const ((m : ℝ) + 2)
      exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
    filter_upwards [hC, hsmall] with n hn hsmall
    let S := boundaryHalfPlane ∩ ball (0 : ℂ) ((m : ℝ) + 2)
    have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
    have hm : MapsTo (g n) S complexStrip := fun z hz ↦ boundaryAffine_mem_strip
      upper (s n) (hε n).le hsmall ⟨hz.1, ball_subset_closedBall hz.2⟩
    refine ⟨(u n).complexMap_smooth.comp (hg n).contMDiff.contMDiffOn hm, ?_⟩
    intro z hz
    constructor
    · have h := (u n).complexMap_comp_equationWithin hH hz (hS z hz) hm
        (hasDerivAt_boundaryAffine upper (s n) (ε n) z).differentiableAt
      simpa only [mfderivWithin_inter (isOpen_ball.mem_nhds hz.2)] using h
    · have h := (u n).norm_boundaryAffine_derivative
        (he'.contMDiff.of_le (by simp)) upper (s n) (ε n) hz (hS z hz) hm
      rw [fderivWithin_inter (isOpen_ball.mem_nhds hz.2), abs_of_pos (hε n)] at h
      exact h.trans_le (hn z ⟨hz.1, ball_subset_closedBall hz.2⟩)
  have hwK (n : ℕ) (z : ℂ) (_ : z ∈ boundaryHalfPlane) : w n z ∈ K :=
    Strip.complexMap_mem_of_range_subset (huK n) (g n z)
  obtain ⟨σ, v, hσ, hv, hcr, hvL, hval, hder, -, hvK⟩ :=
    exists_smooth_halfPlane_limit_of_exhausting_derivative_bounds_confined he he' hK hL hC hJ₀
      hAs hAc hreal htrace hwK hlocal
  have hnorm' : ∀ᶠ n in atTop,
      ‖fderivWithin ℝ (e ∘ w n) boundaryHalfPlane (p n)‖ = 1 := by
    let R := ‖p₀‖ + 1
    have hR : ∀ᶠ n in atTop, ‖p n‖ < R :=
      hplim.norm.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨m, hm⟩ := exists_nat_gt R
    have hsmall : ∀ᶠ n in atTop, ε n * ((m : ℝ) + 2) ≤ 1 := by
      have ht : Tendsto (fun n ↦ ε n * ((m : ℝ) + 2)) atTop (𝓝 0) := by
        simpa using hε₀.mul_const ((m : ℝ) + 2)
      exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ h.le
    filter_upwards [hnorm, hsmall, hR] with n hn hs hpR
    let S := boundaryHalfPlane ∩ ball (0 : ℂ) ((m : ℝ) + 2)
    have hpn : p n ∈ S := ⟨hp n, mem_ball_zero_iff.2 (hpR.trans (by linarith))⟩
    have hm : MapsTo (g n) S complexStrip := fun z hz ↦ boundaryAffine_mem_strip
      upper (s n) (hε n).le hs ⟨hz.1, ball_subset_closedBall hz.2⟩
    have h := (u n).norm_boundaryAffine_derivative (he'.contMDiff.of_le (by simp))
      upper (s n) (ε n) hpn (((uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball) _ hpn) hm
    rw [fderivWithin_inter (isOpen_ball.mem_nhds hpn.2), abs_of_pos (hε n)] at h
    exact h.trans hn
  have hev : ContDiffOn ℝ 1 (e ∘ v) boundaryHalfPlane := contMDiffOn_iff_contDiffOn.1
    ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn (hv.of_le (by simp)))
  have hpσ : Tendsto (p ∘ σ) atTop (𝓝[boundaryHalfPlane] p₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hplim.comp hσ.tendsto_atTop,
      Eventually.of_forall fun n ↦ hp (σ n)⟩
  have hd := (HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hp₀ hder
    (hev.continuousOn_fderivWithin (uniqueDiffOn_setOfPred_le_im 0) le_rfl p₀ hp₀)).comp
      (tendsto_id.prodMk hpσ)
  have hnonzero : ‖fderivWithin ℝ (e ∘ v) boundaryHalfPlane p₀‖ = 1 :=
    tendsto_nhds_unique hd.norm (tendsto_const_nhds.congr'
      ((hσ.tendsto_atTop.eventually hnorm').mono fun _ h ↦ h.symm))
  have hnc : ∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, v x ≠ v y := by
    by_contra! hc
    have heq : EqOn (e ∘ v) (fun _ ↦ e (v p₀)) boundaryHalfPlane :=
      fun z hz ↦ congrArg e (hc z hz p₀ hp₀)
    rw [fderivWithin_congr heq (heq hp₀), fderivWithin_const_apply, norm_zero] at hnonzero
    exact zero_ne_one hnonzero
  have hlimarea (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ boundaryHalfPlane) :
      Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form (w (σ n)) boundaryHalfPlane z)
        atTop (𝓝 (∫ z in K, boundaryAreaDensity form v boundaryHalfPlane z)) :=
    tendsto_compact_halfPlane_area_of_eventual_embedded_C1 form he he'
      (fun m ↦ (hσ.tendsto_atTop.eventually ((hlocal m).choose_spec)).mono
        fun _ hn ↦ hn.1.of_le (by simp)) (hv.of_le (by simp)) hval hder hK hKS
  have hmass (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ boundaryHalfPlane) :
      ∀ᶠ n in atTop, (∫ z in K, boundaryAreaDensity form (w (σ n)) boundaryHalfPlane z) =
        ∫ z in g (σ n) '' K, (u (σ n)).complexDensity z := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hs : ∀ᶠ n in atTop, ε (σ n) * R < 1 := by
      have ht : Tendsto (fun n ↦ ε (σ n) * R) atTop (𝓝 0) := by
        simpa using (hε₀.comp hσ.tendsto_atTop).mul_const R
      exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hs] with n hn
    have heq := boundaryAffine_areaDensity_ae (u (σ n)) hH upper (s (σ n)) (hε (σ n)) hn
    have heqK := ae_mono (Measure.restrict_mono
      (show K ⊆ boundaryHalfPlane ∩ closedBall 0 R from fun z hz ↦ ⟨hKS hz, hR hz⟩)
      le_rfl) heq
    exact (integral_congr_ae heqK).trans
      (integral_boundaryAffine_density upper (s (σ n)) (hε (σ n))
        hK.measurableSet (u (σ n))).symm
  have hbud (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ boundaryHalfPlane) :
      ∀ᶠ n in atTop, (∫ z in K, boundaryAreaDensity form (w (σ n)) boundaryHalfPlane z) ≤ A :=
    (hmass K hK hKS).mono fun n hn ↦ hn.trans_le
      ((footprint_energy_le (u (σ n)) _).trans (hA (σ n)))
  have hnn (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
      0 ≤ boundaryAreaDensity form v boundaryHalfPlane z := by
    rw [boundaryAreaDensity, hcr z hz]
    by_cases h : mfderivWithin 𝓘(ℝ, ℂ) I v boundaryHalfPlane z (1 : ℂ) = 0
    · simp [h]
    · exact ((SmoothTwoForm.tames_iff.1 hJ₀) _ _ h).le
  obtain ⟨hi, hle⟩ := StableExtraction.integrableOn_and_integral_le_of_local_area_limits
    (isClosed_le continuous_const continuous_im)
    (StableExtraction.continuousOn_boundaryAreaDensity form (uniqueDiffOn_setOfPred_le_im 0)
      (hv.of_le (by simp))) hnn hlimarea hbud
  obtain ⟨d, -, hda, hdn, hdK⟩ := exists_holomorphicDisc_of_finite_area_halfPlane_confined
    ⟨he', he⟩ hK hC hω.2 hω.1 hJ₀ hL hv hcr hvL hi (fun z _ ↦ hvK z)
  have hlocalmass (m : ℕ) :=
    (hlimarea (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1))
      ((isCompact_closedBall _ _).of_isClosed_subset
        ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall)
        inter_subset_right) inter_subset_left).congr'
      (hmass _ ((isCompact_closedBall _ _).of_isClosed_subset
        ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall)
        inter_subset_right) inter_subset_left)
  obtain ⟨τ, hτ, hr, hm, hcmp⟩ := exists_shrinking_boundaryFootprints_of_local_mass_limits
    (fun n ↦ u (σ n)) upper (s := s ∘ σ) (ε := ε ∘ σ)
    (hε₀.comp hσ.tendsto_atTop) hi hlocalmass
  exact ⟨d, hdn hnc, hda.le.trans hle, hdK, σ ∘ τ, hσ.comp hτ, hr,
    by simpa only [Function.comp_def, hda, boundaryHalfPlane] using hm, hcmp⟩


/-- **Confined finite-distance boundary disc.** Copy of `exists_disc_of_native_finite_boundary_distance` for
strips with values in a compact set `K` of a target which need not be compact, and a label with closed range.
Hofer-normalized native rescalings at finite rescaled distance from either closed edge give a nonconstant disc for
the actual fixed boundary structure, with area at most the native energy bound, values in `K`, and compact
shrinking full-mass footprints. -/
theorem exists_disc_of_native_finite_boundary_distance_confined
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j : N → M}
    (hL : hω.2.IsLagrangianEmbedding I' j) (hC : IsClosed (range j)) (upper : Bool)
    (hlabel : (if upper then L₁ else L₀) = range j)
    {J₀ : SmoothAlmostComplexStructure I M}
    (hfixed : D.complexStructure.freezeSmooth (if upper then 1 else 0) = J₀)
    {K : Set M} (hK : IsCompact K)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    (huK : ∀ n, range (u n).map ⊆ K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (hc : ∀ n, c n ∈ complexStrip)
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop) {b : ℝ} (hb : 0 ≤ b)
    (hgap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
      atTop (𝓝 b))
    (hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip y‖ ≤ 2)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ d : Floer.HolomorphicDisc I (range j) J₀,
      d.val.Nonconstant ∧ d.val.area form ≤ A ∧ MapsTo d.val (closedBall 0 1) K ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun m ↦ |ε (σ m)| * ((m : ℝ) + 1)) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ∫ z in boundaryAffine upper (c (σ m)).re (ε (σ m)) ''
          (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)), (u (σ m)).complexDensity z)
          atTop (𝓝 (d.val.area form)) ∧
        ∀ m, IsCompact (boundaryAffine upper (c (σ m)).re (ε (σ m)) ''
          (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1))) := by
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
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip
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
  exact exists_disc_of_native_boundary_rescaling_confined hω he he' hL hC
    upper hlabel hfixed hK u hH huK
    hε hε₀ hbd hp hp₀ hplim (hscale.mono fun n hn ↦ by simpa only [hgp] using hn.1) hA

end JainFirst.Unconditional.CrossBlock.Confined

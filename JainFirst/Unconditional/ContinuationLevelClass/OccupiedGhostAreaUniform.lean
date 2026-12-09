module

public import JainFirst.Unconditional.ContinuationLevelClass.OccupiedGhostLocalUniform
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentSmallGradient
import JainFirst.StableExtraction2Area
import Mathlib.Tactic.Linarith

/-! The checked mean-value estimate applies on complete compact tests
off the genuine old sites. No area bound across an occupied site,
synthetic neck equation, or annulus-wide vanishing is required. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "IC" => 𝓘(ℝ,ℂ)

theorem native_occupied_ghost_uniform_on_complete_clean_shells
    {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hJ : form.Tames J) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    {S : Set ℂ} (hS : IsOpen S) {v : ℕ → ℂ → M} {O : ℕ → Set ℂ}
    (hO : ∀ n, IsOpen (O n)) (hSmooth : ∀ n, ContMDiffOn IC I 3 (v n) (O n))
    (hConf : ∀ n, MapsTo (v n) (O n) K)
    (hCR : ∀ n z, z ∈ O n →
      mfderiv IC I (v n) z Complex.I = J (v n z) (mfderiv IC I (v n) z (1:ℂ)))
    (hInside : ∀ T, IsCompact T → T ⊆ S → ∀ᶠ n in atTop, T ⊆ O n)
    (hArea : ∀ T, IsCompact T → T ⊆ S →
      Tendsto (fun n ↦ ∫ z in T, boundaryAreaDensity form (v n) univ z) atTop (𝓝 0))
    {q : M} (hVal : ∀ x ∈ S, Tendsto (fun n ↦ v n x) atTop (𝓝 q)) :
    TendstoLocallyUniformlyOn (fun n ↦ e ∘ v n) (fun _ ↦ e q) atTop S := by
  apply native_ghost_locally_uniform_of_fixed_ball_estimates
  · intro x hx
    exact (he.continuous.tendsto q).comp (hVal x hx)
  · intro x hx
    obtain ⟨r0,hr0,hB⟩ := Metric.mem_nhds_iff.1 (hS.mem_nhds hx)
    let r := r0/3
    have hr : 0 < r := by dsimp [r]; positivity
    let T := closedBall x (2*r)
    have hT : IsCompact T := isCompact_closedBall _ _
    have hTS : T ⊆ S := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hB
    have hIn := hInside T hT hTS
    have hEach (z : ℂ) (hz : z ∈ closedBall x r) : closedBall z r ⊆ T := by
      intro y hy
      have hDist := (dist_triangle y z x).trans (add_le_add (mem_closedBall.1 hy) (mem_closedBall.1 hz))
      exact mem_closedBall.2 (by linarith only [hDist])
    refine ⟨r,hr,?_,?_⟩
    · filter_upwards [hIn] with n hn y hy
      have hT' : closedBall x r ⊆ T := closedBall_subset_closedBall (by linarith)
      have hd := contMDiffOn_iff_contDiffOn.1
        ((heS.of_le (by simp)).comp_contMDiffOn (hSmooth n))
      exact (hd.contDiffAt ((hO n).mem_nhds (hn (hT' hy)))).differentiableAt (by norm_num)
    · intro η hη
      obtain ⟨δ,hδ,hSmall⟩ := exists_interior_small_scaled_gradient hJ he heS hK (mul_pos hr hη)
      filter_upwards [hIn,(hArea T hT hTS).eventually (gt_mem_nhds hδ)] with n hn hMass z hz
      have hInt : IntegrableOn (boundaryAreaDensity form (v n) univ) T := by
        refine ContinuousOn.integrableOn_compact hT ?_
        refine ((StableExtraction.continuousOn_boundaryAreaDensity form (hO n).uniqueDiffOn
          ((hSmooth n).of_le (by norm_num))).mono hn).congr ?_
        intro v' hv
        rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
          mfderivWithin_of_mem_nhds ((hO n).mem_nhds (hn hv))]
      have hNonneg (y : ℂ) (hy : y ∈ T) : 0 ≤ boundaryAreaDensity form (v n) univ y := by
        rw [boundaryAreaDensity,mfderivWithin_univ,hCR n y (hn hy)]
        by_cases h : mfderiv IC I (v n) y (1:ℂ) = 0
        · simp [h]
        · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ h).le
      have hCB := hEach z hz
      have hSub := ball_subset_closedBall.trans hCB
      have hLess := (setIntegral_mono_set hInt
        (ae_restrict_of_forall_mem hT.measurableSet hNonneg) hSub.eventuallySubset).trans_lt hMass
      have h := hSmall (hO n) (hSmooth n) (hCR n) (hConf n) hr (hCB.trans hn)
        (hInt.mono_set hSub) hLess
      exact (lt_of_mul_lt_mul_left h hr.le).le

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_occupied_ghost_uniform_on_complete_clean_shells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_occupied_ghost_uniform_on_complete_clean_shells

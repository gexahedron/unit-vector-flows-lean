module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShell
import Mathlib.Analysis.Complex.Convex

/-! A true small-area relative half-disc with one marked sample lies in a
single marked neighbourhood, including its actual real boundary. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_original_small_area_half_disc_whole_mark_control
    {E H M F H' N W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hω : Ω.IsSymplectic) (hJ : Ω.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j))
    {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) {p : M} {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ margin > (0:ℝ), ∃ θ > (0:ℝ),
      ∀ {w : ℂ → M} {O : Set ℂ}, IsOpen O → ContMDiffOn IC I 3 w (HP ∩ O) →
        (∀ z ∈ HP ∩ O, mfderivWithin IC I w HP z Complex.I =
          J (w z) (mfderivWithin IC I w HP z (1:ℂ))) →
        (∀ z ∈ O, z.im = 0 → w z ∈ range j) → MapsTo w (HP ∩ O) K →
        ∀ {c a : ℂ} {r : ℝ}, 0 < r → HP ∩ closedBall c r ⊆ O →
          a ∈ HP ∩ ball c (r/2) → dist (e (w a)) (e p) < margin →
          (∫ z in HP ∩ closedBall c r, boundaryAreaDensity Ω w HP z) < θ →
          MapsTo w (HP ∩ ball c (r/2)) U := by
  obtain ⟨η,hη,hMap⟩ := ((he.isInducing.basis_nhds
    (Metric.nhds_basis_ball (x := e p))).mem_iff).1 hU
  obtain ⟨θ,hθ,hSmall⟩ := exists_boundary_neck_small_scaled_gradient hω hJ hL hLC he heS hK
    (show 0 < η/4 by positivity)
  refine ⟨η/2,half_pos hη,θ,hθ,?_⟩
  intro w O hO hw hCR hTrace hwK c a r hr hDisk ha hAnchor hMass
  let T := HP ∩ closedBall c r
  let S := HP ∩ ball c (r/2)
  have hClose : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have hTC : IsCompact T := (isCompact_closedBall c r).inter_left hClose
  have hTS : S ⊆ T := inter_subset_inter_right _
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le)))
  have hEach (z : ℂ) (hz : z ∈ S) : HP ∩ closedBall z (r/2) ⊆ T := by
    intro y hy
    have hD := (dist_triangle y z c).trans
      (add_le_add (mem_closedBall.1 hy.2) (mem_ball.1 hz.2).le)
    exact ⟨hy.1,mem_closedBall.2 (by linarith only [hD])⟩
  have hInt := boundary_neck_integrable_area (form := Ω) hO hw hTC
    (fun z hz ↦ ⟨hz.1,hDisk hz⟩)
  have hPos (z : ℂ) (hz : z ∈ T) : 0 ≤ boundaryAreaDensity Ω w HP z :=
    boundary_neck_area_nonneg hJ (hCR z ⟨hz.1,hDisk hz⟩)
  have hDer (z : ℂ) (hz : z ∈ S) : ‖fderivWithin ℝ (e ∘ w) S z‖ ≤ (η/4)/r := by
    have hSub := hEach z hz
    have hMass' := (setIntegral_mono_set hInt (ae_restrict_of_forall_mem hTC.measurableSet hPos)
      hSub.eventuallySubset).trans_lt hMass
    have h := hSmall hO hw hCR hTrace hwK hz.1 hr (hSub.trans hDisk) (hInt.mono_set hSub) hMass'
    rw [show S = HP ∩ ball c (r/2) from rfl,fderivWithin_inter (isOpen_ball.mem_nhds hz.2)]
    exact ((lt_div_iff₀ hr).2 (by simpa only [mul_comm r] using h)).le
  have hd : DifferentiableOn ℝ (e ∘ w) S := by
    have h := contMDiffOn_iff_contDiffOn.1 ((heS.of_le (by simp)).comp_contMDiffOn hw)
    exact (h.differentiableOn (by norm_num)).mono (fun z hz ↦ ⟨hz.1,hDisk (hTS hz)⟩)
  intro z hz
  have hConv : Convex ℝ S := (convex_halfSpace_im_ge 0).inter (convex_ball c (r/2))
  have hNorm := hConv.norm_image_sub_le_of_norm_fderivWithin_le hd hDer ha hz
  have hDist : ‖z-a‖ ≤ r := by
    rw [← dist_eq_norm]
    have haD : dist c a < r/2 := by simpa only [dist_comm] using mem_ball.1 ha.2
    linarith [dist_triangle z c a,mem_ball.1 hz.2]
  have hMul : (η/4)/r*r = η/4 := by field_simp [hr.ne']
  have hNear : dist (e (w z)) (e (w a)) ≤ η/4 := by
    have h := hNorm.trans (mul_le_mul_of_nonneg_left hDist (by positivity : 0 ≤ (η/4)/r))
    rw [hMul] at h
    simpa only [Function.comp_apply,dist_eq_norm] using h
  apply hMap
  change dist (e (w z)) (e p) < η
  linarith [dist_triangle (e (w z)) (e (w a)) (e p)]

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_original_small_area_half_disc_whole_mark_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_original_small_area_half_disc_whole_mark_control

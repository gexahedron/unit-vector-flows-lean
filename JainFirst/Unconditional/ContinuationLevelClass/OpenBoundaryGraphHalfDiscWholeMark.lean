module

public import JainFirst.Unconditional.ContinuationLevelClass.OpenCompactSubtypeHalfDiscTarget
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualOpen

/-! Locally tame original graph version of small half-disc mark
control. Real-edge trace and area are not extended across the boundary. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open ContinuationBubbles ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane


theorem exists_open_boundary_graph_half_disc_whole_mark_control
    {E H M F H' N W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hω : Ω.IsSymplectic) (U : Opens M)
    (hT : ∀ x ∈ U, ∀ v ≠ 0, 0 < Ω.eval₂ x v (J x v))
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) {p : M} (hp : p ∈ K)
    {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ margin > (0:ℝ), ∃ θ > (0:ℝ),
      ∀ {w : ℂ → M} {O : Set ℂ}, IsOpen O → O ⊆ {z : ℂ | z.im < 1} →
        ContMDiffOn IC I ∞ w (HP ∩ O) → MapsTo w (HP ∩ O) K →
        (∀ z ∈ O, 0 < z.im → mfderiv IC I w z Complex.I =
          J (w z) (mfderiv IC I w z (1:ℂ))) →
        (∀ z ∈ O, z.im = 0 → w z ∈ range j) →
        ∀ {c a : ℂ} {r : ℝ}, 0 < r → HP ∩ closedBall c r ⊆ O →
          a ∈ HP ∩ ball c (r/2) → dist (e (w a)) (e p) < margin →
          (∫ z in HP ∩ closedBall c r, boundaryAreaDensity Ω w HP z) < θ →
          MapsTo w (HP ∩ ball c (r/2)) V := by
  let base : U := ⟨p,hKU hp⟩
  let ΩU := (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω : SmoothTwoForm I U)
  obtain ⟨margin,hmargin,θ,hθ,hMark⟩ := exists_compact_open_subtype_half_disc_mark_control
    (J := J) hω U hT hL hLC he heS hK hKU hp hV
  refine ⟨margin,hmargin,θ,hθ,?_⟩
  intro w O hO hO1 hw hwK hEq hTrace c a r hr hDisc ha hNear hSmall
  obtain ⟨f,hf,hRead,hfEq,hArea⟩ := exists_open_boundary_graph_window_lift
    (form := Ω) (J := J) U base hO hO1 hw (hwK.mono_right hKU) hEq
  have hKf : MapsTo (Subtype.val ∘ f) (HP ∩ O) K := fun z hz ↦ by
    change (f z : M) ∈ K
    rw [show (f z : M) = w z from hRead hz]
    exact hwK hz
  have hTrace' (z : ℂ) (hz : z ∈ O) (hIm : z.im = 0) : (f z : M) ∈ range j := by
    rw [show (f z : M) = w z from hRead ⟨hIm.ge,hz⟩]
    exact hTrace z hz hIm
  have hInside : HP ∩ ball c (r/2) ⊆ HP ∩ O := fun z hz ↦
    ⟨hz.1,hDisc ⟨hz.1,(closedBall_subset_closedBall (half_le_self hr.le)) (ball_subset_closedBall hz.2)⟩⟩
  have hNear' : dist (e (f a : M)) (e p) < margin := by
    rwa [show (f a : M) = w a from hRead (hInside ha)]
  have hArea' : (∫ z in HP ∩ closedBall c r,boundaryAreaDensity ΩU f HP z) =
      ∫ z in HP ∩ closedBall c r,boundaryAreaDensity Ω w HP z := by
    apply integral_congr_ae
    have hTc : MeasurableSet (HP ∩ closedBall c r) :=
      (isClosed_le (continuous_const : Continuous (fun _ : ℂ ↦ (0:ℝ))) Complex.continuous_im).measurableSet.inter
        measurableSet_closedBall
    have hAe : ∀ᵐ z : ℂ, z.im ≠ 0 := by
      rw [ae_iff]
      simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
    filter_upwards [ae_restrict_mem hTc,ae_restrict_of_ae hAe] with z hz hIm
    exact hArea z (hDisc hz) (lt_of_le_of_ne hz.1 (Ne.symm hIm))
  have h := hMark hO (hf.of_le (by simp)) hfEq hTrace' hKf hr hDisc ha hNear' (hArea'.trans_lt hSmall)
  intro z hz
  have hzV : (f z : M) ∈ V := h hz
  rw [show (f z : M) = w z from hRead (hInside hz)] at hzV
  exact hzV

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_open_boundary_graph_half_disc_whole_mark_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_open_boundary_graph_half_disc_whole_mark_control

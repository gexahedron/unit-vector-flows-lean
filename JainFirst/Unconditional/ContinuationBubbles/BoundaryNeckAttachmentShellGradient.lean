module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentEstimate
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentSmallGradient
public import JainFirst.Unconditional.CrossBlock.Compactness.BoundaryPuncture

/-! Compact confinement and genuine small area control the scaled
derivative on every padded half-annulus shell. Near the real edge the
estimate is applied on an auxiliary half-disc with its center displaced
along the genuine boundary; no zero extension or guessed reflection is
used. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_boundary_neck_small_scaled_gradient
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (hLC : IsClosed (range j))
    {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {u : ℂ → M} {Ω : Set ℂ}, IsOpen Ω →
      ContMDiffOn IC I 3 u (HP ∩ Ω) →
      (∀ w ∈ HP ∩ Ω, mfderivWithin IC I u HP w Complex.I =
        J (u w) (mfderivWithin IC I u HP w (1 : ℂ))) →
      (∀ w ∈ Ω, w.im = 0 → u w ∈ range j) →
      MapsTo u (HP ∩ Ω) K → ∀ {z : ℂ} {r : ℝ}, z ∈ HP → 0 < r →
      HP ∩ closedBall z (r/2) ⊆ Ω →
      IntegrableOn (boundaryAreaDensity form u HP) (HP ∩ closedBall z (r/2)) →
      (∫ w in HP ∩ closedBall z (r/2), boundaryAreaDensity form u HP w) < δ →
      r * ‖fderivWithin ℝ (e ∘ u) HP z‖ < η := by
  obtain ⟨δi,hδi,hIntGrad⟩ := exists_interior_small_scaled_gradient hJ he heS hK
    (η := η/16) (by positivity)
  obtain ⟨δb,hδb,C,hC,hBdGrad⟩ :=
    CrossBlock.Confined.exists_boundaryPuncture_ambient_gradient_bound_confined hJ hL hLC he heS hK
  let δ := min δi (min δb ((η/16)^2 / C))
  refine ⟨δ,lt_min hδi (lt_min hδb (by positivity)),?_⟩
  intro u Ω hΩ hu hCR huL huK z r hz hr hBox hInt hMass
  let A := boundaryAreaDensity form u HP
  let T := HP ∩ closedBall z (r/2)
  have hTΩ : T ⊆ HP ∩ Ω := fun _ hw ↦ ⟨hw.1,hBox hw⟩
  have hmeas : MeasurableSet T :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter measurableSet_closedBall
  have hA0 (w : ℂ) (hw : w ∈ T) : 0 ≤ A w := by
    change 0 ≤ boundaryAreaDensity form u HP w
    rw [boundaryAreaDensity,hCR w (hTΩ hw)]
    by_cases h : mfderivWithin IC I u HP w (1 : ℂ) = 0
    · simp [h]
    · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ h).le
  have hmono {B : Set ℂ} (hBT : B ⊆ T) : (∫ w in B,A w) ≤ ∫ w in T,A w :=
    setIntegral_mono_set hInt (ae_restrict_of_forall_mem hmeas hA0) hBT.eventuallySubset
  by_cases hzI : r/16 < z.im
  · let Ω' := Ω ∩ {w : ℂ | 0 < w.im}
    have hΩ' : IsOpen Ω' := hΩ.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hDom : Ω' ⊆ HP ∩ Ω := fun w hw ↦ ⟨(show 0 < w.im from hw.2).le,hw.1⟩
    have hNh (w : ℂ) (hw : w ∈ Ω') : HP ∈ 𝓝 w :=
      mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw.2)
        fun z h ↦ (show 0 < z.im from h).le
    have hIncl : closedBall z (r/16) ⊆ Ω' := by
      intro w hw
      have hd := mem_closedBall.1 hw
      have hIm := Complex.abs_im_le_norm (w-z)
      rw [Complex.sub_im,← dist_eq_norm] at hIm
      have hPos : 0 < w.im := by linarith [(abs_le.1 hIm).1]
      exact ⟨hBox ⟨hPos.le,mem_closedBall.2 (by linarith)⟩,hPos⟩
    have hIncl' : ball z (r/16) ⊆ T := by
      intro w hw
      have hw' := ball_subset_closedBall hw
      exact ⟨(show 0 < w.im from (hIncl hw').2).le,(closedBall_subset_closedBall (by linarith) hw')⟩
    have hAeq (w : ℂ) (hw : w ∈ ball z (r/16)) :
        boundaryAreaDensity form u univ w = A w := by
      simp only [A,boundaryAreaDensity,mfderivWithin_univ,
        mfderivWithin_of_mem_nhds (hNh w (hIncl (ball_subset_closedBall hw)))]
    have hAInt : IntegrableOn (boundaryAreaDensity form u univ) (ball z (r/16)) :=
      (hInt.mono_set hIncl').congr_fun (fun w hw ↦ (hAeq w hw).symm) measurableSet_ball
    have hh := hIntGrad hΩ' (hu.mono hDom) (fun w hw ↦ by
        have h := hCR w (hDom hw)
        rw [mfderivWithin_of_mem_nhds (hNh w hw)] at h
        exact h) (huK.mono_left hDom) (by positivity : 0 < r/16) hIncl hAInt
      (by rw [setIntegral_congr_fun measurableSet_ball hAeq]
          exact (hmono hIncl').trans_lt (hMass.trans_le (min_le_left _ _)))
    rw [fderivWithin_of_mem_nhds (hNh z (hIncl (mem_closedBall_self (by positivity))))]
    linarith only [hh]
  · let x : ℂ := (z.re + r/16 : ℝ)
    let R := r/3
    let d := dist z x
    have hx : x.im = 0 := Complex.ofReal_im _
    have hdLo : r/16 ≤ d := by
      have h := Complex.abs_re_le_norm (z-x)
      rw [Complex.sub_re,← dist_eq_norm] at h
      have hxre : x.re = z.re + r/16 := Complex.ofReal_re _
      linarith [(abs_le.1 h).1]
    have hdHi : d ≤ r/8 := by
      have heq : z-x = (-(r/16) : ℝ) + (z.im : ℂ)*Complex.I := by
        apply Complex.ext <;> simp [x]
      rw [show d = ‖z-x‖ from dist_eq_norm _ _,heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity : 0 < r/16),
        abs_of_nonneg hz]
      linarith [le_of_not_gt hzI]
    have hd : 0 < d := (by positivity : 0 < r/16).trans_le hdLo
    have hBT : HP ∩ ball x R ⊆ T := by
      intro w hw
      have h := dist_triangle w x z
      rw [dist_comm x z] at h
      have h' := mem_ball.1 hw.2
      exact ⟨hw.1,mem_closedBall.2 (by dsimp [R] at h'; linarith)⟩
    have hPad : HP ∩ (ball x R \ {x}) ⊆ HP ∩ Ω :=
      (inter_subset_inter_right _ sdiff_subset).trans (hBT.trans hTΩ)
    have hzIn : z ∈ HP ∩ (ball x (R/2) \ {x}) :=
      ⟨hz,mem_ball.2 (by dsimp [R]; linarith),
        fun h ↦ hd.ne' (dist_eq_zero.2 h)⟩
    have hSmallBT : HP ∩ ball x (2*d) ⊆ T :=
      (inter_subset_inter_right _ (ball_subset_ball (by dsimp [R]; linarith))).trans hBT
    have hSmallMass : (∫ w in HP ∩ ball x (2*d),A w) < δ :=
      (hmono hSmallBT).trans_lt hMass
    have hh := hBdGrad hx (hu.mono hPad) (fun w hw ↦ hCR w (hPad hw))
      (fun w hw hzero ↦ huL w (hPad ⟨hzero.ge,hw⟩).2 hzero)
      (huK.mono_left hPad) (hInt.mono_set hBT) z hzIn
      (hSmallMass.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    change d^2 * ‖fderivWithin ℝ (e ∘ u) HP z‖^2 ≤
      C * ∫ w in HP ∩ ball x (2*d),A w at hh
    have hUpper : C * (∫ w in HP ∩ ball x (2*d),A w) < (η/16)^2 := by
      have hs := (lt_div_iff₀ hC).1
        (hSmallMass.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      simpa only [mul_comm] using hs
    have hNorm := norm_nonneg (fderivWithin ℝ (e ∘ u) HP z)
    have hProd : d * ‖fderivWithin ℝ (e ∘ u) HP z‖ < η/16 := by
      have h := hh.trans_lt hUpper
      rw [← mul_pow] at h
      exact (sq_lt_sq₀ (mul_nonneg hd.le hNorm) (by positivity)).1 h
    have hl := mul_le_mul_of_nonneg_right hdLo hNorm
    linarith only [hProd,hl]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_small_scaled_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_small_scaled_gradient

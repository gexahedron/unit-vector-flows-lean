module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShell
public import JainFirst.RelativePrimitive
import all JainFirst.CompactnessG3cBoundaryAction
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Relative Stokes for the original half-annular graph area. Its two
real radial edges contribute exactly zero by the actual Lagrangian label,
so endpoint radius-scaled derivatives suffice, uniformly in the modulus. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology Interval

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_boundary_neck_relative_area_le_scaled_gradient
    (hω : form.IsSymplectic) {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    {e : M → W} (he : IsSmoothEmbedding I 𝓘(ℝ,W) ∞ e)
    {p : M} (hp : p ∈ range j) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ A > 0,
      ∀ {u : ℂ → M} {O : Set ℂ}, IsOpen O →
      ContMDiffOn IC I 3 u (HP ∩ O) → MapsTo u (HP ∩ O) U →
      (∀ z ∈ O, z.im = 0 → u z ∈ range j) →
      ∀ {z₀ : ℂ} {a b ξ : ℝ}, z₀.im = 0 → 0 < a → a ≤ b → 0 ≤ ξ →
      boundaryNeckHalfAnnulus z₀ a b ⊆ O →
      (∀ r ∈ ({a,b} : Set ℝ), ∀ z ∈ boundaryNeckHalfAnnulus z₀ r r,
        r * ‖fderivWithin ℝ (e ∘ u) HP z‖ ≤ ξ) →
      |∫ z in boundaryNeckHalfAnnulus z₀ a b,boundaryAreaDensity form u HP z| ≤ A*ξ^2 := by
  let _ : T2Space M := he.isEmbedding.t2Space
  let _ : SecondCountableTopology M := he.isEmbedding.secondCountableTopology
  let _ : Nonempty M := ⟨p⟩
  obtain ⟨U₀,V,α,hLU,hV,heV,hα,hαL,hdα⟩ :=
    exists_relativePrimitive_comp_isSmoothEmbedding hω.isNondegenerate hω.isClosed hL he
  let B := ‖fderiv ℝ α (e p)‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let V₀ := V ∩ (fun x ↦ ‖fderiv ℝ α x‖) ⁻¹' Iio B
  have hV₀ : IsOpen V₀ := (hα.continuousOn_fderiv_of_isOpen hV (by simp)).norm.isOpen_inter_preimage
    hV isOpen_Iio
  let U := (U₀ : Set M) ∩ e ⁻¹' V₀
  have hU : IsOpen U := U₀.isOpen.inter (hV₀.preimage he.contMDiff.continuous)
  have hpU : p ∈ U := ⟨hLU hp,heV (hLU hp),by dsimp [B]; simp⟩
  refine ⟨U,hU,hpU,2 * (B*Real.pi) * Real.pi,by positivity,?_⟩
  intro u O hO hu huU huL z₀ a b ξ hz₀ ha hab hξ hAnn hBound
  let T := HP ∩ O
  let f := e ∘ u
  let g := boundaryAreaDensity form u HP
  have hH : {z : ℂ | z₀.im ≤ z.im} = HP := by simp [boundaryHalfPlane,hz₀]
  have hf : ContDiffOn ℝ 2 f T := contMDiffOn_iff_contDiffOn.mp
    ((he.contMDiff.of_le (by simp)).comp_contMDiffOn (hu.of_le (by norm_num)))
  have hfV : MapsTo f T V := fun z hz ↦ (huU hz).2.1
  have hηB (z : ℂ) (hz : z ∈ T) : ‖fderiv ℝ α (f z)‖ ≤ B :=
    (mem_Iio.1 (huU hz).2.2).le
  have hTrace (z : ℂ) (hz : z ∈ O) (him : z.im = 0) : α (f z) = 0 := hαL _ (huL z hz him)
  have huD : UniqueDiffOn ℝ T := (uniqueDiffOn_setOfPred_le_im 0).inter hO
  have hg : ContinuousOn g T := by
    refine (StableExtraction.continuousOn_boundaryAreaDensity form huD
      (hu.of_le (by norm_num))).congr ?_
    intro z hz
    simp only [g,T,boundaryAreaDensity,mfderivWithin_inter (hO.mem_nhds hz.2)]
  have hEq (z : ℂ) (hz : z ∈ T) :
      extDeriv α (f z) ![fderivWithin ℝ f HP z 1,fderivWithin ℝ f HP z Complex.I] = g z := by
    have hd := mfderivWithin_comp (u := univ) z
      (he.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (hu.mdifferentiableOn (by norm_num) z hz) (mapsTo_univ _ _) (huD.uniqueMDiffOn z hz)
    rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin,
      fderivWithin_inter (hO.mem_nhds hz.2), mfderivWithin_inter (hO.mem_nhds hz.2)] at hd
    have hd' (v : ℂ) : fderivWithin ℝ f HP z v =
        mfderiv I 𝓘(ℝ,W) e (u z) (mfderivWithin IC I u HP z v) :=
      DFunLike.congr_fun hd (show TangentSpace IC z from v)
    rw [hd',hd']
    exact hdα _ (huU hz).1 _ _
  let action (r : ℝ) := ∫ t in 0..Real.pi, α (f (circleMap z₀ r t))
    (fun _ ↦ fderivWithin ℝ f HP (circleMap z₀ r t) (circleMap 0 r t * Complex.I))
  have hStokes : (∫ z in boundaryNeckHalfAnnulus z₀ a b,g z) = action b - action a := by
    have h := integral_upperHalfAnnulus_eq_sub_relativeAction
      (η := α) (x₀ := z₀) (f := f) (g := g) ha.le hab hO hV
      (show ContDiffOn ℝ 2 f ({z : ℂ | z₀.im ≤ z.im} ∩ O) by rw [hH]; exact hf)
      (hα.of_le (by simp))
      (show MapsTo f ({z : ℂ | z₀.im ≤ z.im} ∩ O) V by rw [hH]; exact hfV)
      (by simpa only [hz₀,boundaryNeckHalfAnnulus] using hAnn)
      (show ContinuousOn g ({z : ℂ | z₀.im ≤ z.im} ∩ O) by rw [hH]; exact hg)
      (by rw [hH]; exact fun z hz _ ↦ hEq z hz)
      (fun z hz him ↦ hTrace z hz (him.trans hz₀))
    simpa only [hH,hz₀,boundaryNeckHalfAnnulus,boundaryHalfPlane,action] using h
  have hAction (r : ℝ) (hr : r ∈ Icc a b) (hr' : r ∈ ({a,b} : Set ℝ)) :
      |action r| ≤ (B*Real.pi)*Real.pi*ξ^2 := by
    have hr0 : 0 < r := ha.trans_le hr.1
    have hDig (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
        circleMap z₀ r t ∈ boundaryNeckHalfAnnulus z₀ r r := by
      have hIm : (circleMap z₀ r t).im = r * Real.sin t := by
        simp [circleMap, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_sin,hz₀]
      have hnorm := norm_circleMap_sub_center z₀ hr0.le t
      exact ⟨by rw [hIm]; exact mul_nonneg hr0.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2),
        hnorm.ge,hnorm.le⟩
    have hO' (t : ℝ) (ht : t ∈ Icc 0 Real.pi) : circleMap z₀ r t ∈ O :=
      hAnn ⟨(hDig t ht).1,hr.1.trans (hDig t ht).2.1,(hDig t ht).2.2.trans hr.2⟩
    have hstart : α (f (z₀ + (r : ℂ))) = 0 := hTrace _ (by simpa [circleMap] using hO' 0 ⟨le_rfl,Real.pi_pos.le⟩)
      (by simp [hz₀])
    have hh := abs_relativeAction_upperHalfCircle_le
      (x₀ := z₀) (η := α) hr0 hO hV
      (show ContDiffOn ℝ 2 f ({z : ℂ | z₀.im ≤ z.im} ∩ O) by rw [hH]; exact hf)
      (hα.of_le (by simp))
      (show MapsTo f ({z : ℂ | z₀.im ≤ z.im} ∩ O) V by rw [hH]; exact hfV)
      hO' hstart (by rw [hH]; exact hηB)
    rw [hH] at hh
    have hVel (t : ℝ) (ht : t ∈ Icc 0 Real.pi) :
        ‖fderivWithin ℝ f HP (circleMap z₀ r t) (circleMap 0 r t * Complex.I)‖ ≤ ξ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_mul,Complex.norm_I,mul_one,norm_circleMap_zero,abs_of_pos hr0,mul_comm]
      exact hBound r hr' _ (hDig t ht)
    have hVelC : ContinuousOn
        (fun t ↦ ‖fderivWithin ℝ f HP (circleMap z₀ r t) (circleMap 0 r t * Complex.I)‖ ^ 2)
        (Icc 0 Real.pi) := by
      have hd := (hf.continuousOn_fderivWithin huD (by norm_num)).congr
        (fun z (hz : z ∈ T) ↦ (fderivWithin_inter (hO.mem_nhds hz.2)).symm)
      exact (((hd.comp (continuous_circleMap _ _).continuousOn (fun t ht ↦
          ⟨(hDig t ht).1,hO' t ht⟩)).clm_apply
        ((continuous_circleMap _ _).mul continuous_const).continuousOn).norm).pow 2
    have hI : ∫ t in 0..Real.pi,
        ‖fderivWithin ℝ f HP (circleMap z₀ r t) (circleMap 0 r t * Complex.I)‖ ^ 2 ≤
        Real.pi * ξ^2 := by
      have h := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
        (hVelC.intervalIntegrable_of_Icc Real.pi_pos.le) (intervalIntegrable_const)
        (fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hVel t ht) 2)
      simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using h
    have h := hh.trans (mul_le_mul_of_nonneg_left hI (mul_nonneg hB.le Real.pi_pos.le))
    simpa only [action,mul_assoc] using h
  rw [hStokes]
  refine (abs_sub _ _).trans ?_
  have ha' := hAction a ⟨le_rfl,hab⟩ (by simp)
  have hb' := hAction b ⟨hab,le_rfl⟩ (by simp)
  linarith

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_relative_area_le_scaled_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_relative_area_le_scaled_gradient

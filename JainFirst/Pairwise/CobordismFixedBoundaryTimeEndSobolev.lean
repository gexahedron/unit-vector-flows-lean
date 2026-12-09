module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndL2
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The closed infinite strip energy-to-fourth-power estimate

The estimate uses the two literal strip directions and applies to compact
smooth sections, including sections meeting either horizontal edge.
A separate one-dimensional fundamental theorem of calculus is applied
in each direction; integrating the product of the slice bounds gives
uniform control on the full infinite strip.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff RealInnerProductSpace

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
set_option quotPrecheck false in
local notation "S" => ((univ : Set ℝ) ×ˢ Width)
local notation "dt" => stdComplexLineImag
local notation "ds" => stdComplexLineReal
set_option quotPrecheck false in
local notation "m" => ((volume : Measure ℝ).restrict Width)

private theorem fixedBoundary_timeEnd_volume_eq : (volume : Measure Point).restrict S =
    (volume : Measure ℝ).prod m := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private theorem fixedBoundary_timeEnd_integral_const_width (c : ℝ) :
    (∫ _ : ℝ, c ∂m) = c := by
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
  simp

private theorem fixedBoundary_norm_sq_sub_le_sliceIntegral
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {w w' : ℝ → V} (hw : ∀ s, HasDerivAt w (w' s) s) (hw' : Continuous w')
    (a b : ℝ) {Q : Set ℝ} (hQ : Set.uIoc a b ⊆ Q)
    (hint : IntegrableOn (fun s ↦ ‖w s‖ ^ 2 + ‖w' s‖ ^ 2) Q) :
    ‖‖w b‖ ^ 2 - ‖w a‖ ^ 2‖ ≤ ∫ s in Q, ‖w s‖ ^ 2 + ‖w' s‖ ^ 2 := by
  let g (s : ℝ) := 2 * ⟪w s, w' s⟫
  have hwc : Continuous w := continuous_iff_continuousAt.2 (fun s ↦ (hw s).continuousAt)
  have hg : Continuous g := continuous_const.mul (hwc.inner hw')
  have hDeriv (s : ℝ) : HasDerivAt (fun x ↦ ‖w x‖ ^ 2) (g s) s := (hw s).norm_sq
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hDeriv s)
    (hg.intervalIntegrable a b)
  have hN (s : ℝ) : ‖g s‖ ≤ ‖w s‖ ^ 2 + ‖w' s‖ ^ 2 := by
    change ‖2 * ⟪w s, w' s⟫‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) (w s) (w' s)) (by norm_num)).trans
      (by nlinarith only [sq_nonneg (‖w s‖ - ‖w' s‖)])
  rw [← hFTC]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  have hgi : IntegrableOn (fun x ↦ ‖g x‖) (Set.uIoc a b) :=
    (hg.norm.continuousOn.integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc
  refine (integral_mono hgi (hint.mono_set hQ) hN).trans ?_
  exact setIntegral_mono_set hint (Eventually.of_forall (fun s ↦ by positivity))
    (Eventually.of_forall (fun s hs ↦ hQ hs))

private theorem fixedBoundary_timeEnd_sobolevFour_hilbert
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u : Point → V) (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u) :
    (∫ z in S, ‖u z‖ ^ 4) ≤ 2 *
      (∫ z in S, ‖u z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy u z) ^ 2 := by
  let g (z : Point) := ‖u z‖ ^ 2
  let us (z : Point) := fderiv ℝ u z ds
  let ut (z : Point) := fderiv ℝ u z dt
  let G (z : Point) := g z + ‖us z‖ ^ 2
  let H (z : Point) := 2 * g z + ‖ut z‖ ^ 2
  let E (z : Point) := g z + (‖us z‖ ^ 2 + ‖ut z‖ ^ 2)
  let A (t : ℝ) := ∫ s : ℝ, G (s, t)
  let B (s : ℝ) := ∫ t : ℝ, H (s, t) ∂m
  have hg : Continuous g := hu.continuous.norm.pow 2
  have hs : Continuous us := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht : Continuous ut := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hG : Continuous G := hg.add (hs.norm.pow 2)
  have hH : Continuous H := (continuous_const.mul hg).add (ht.norm.pow 2)
  have hE : Continuous E := hg.add ((hs.norm.pow 2).add (ht.norm.pow 2))
  have fZero (z : Point) (hz : z ∉ tsupport u) : u z = 0 ∧ fderiv ℝ u z = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport hz, fderiv_of_notMem_tsupport ℝ hz⟩
  have hp (f : Point → ℝ) (hf : Continuous f) (h0 : ∀ z, z ∉ tsupport u → f z = 0) :
      Integrable f (volume.restrict S) := by
    apply hf.integrable_of_hasCompactSupport ?_ |>.integrableOn
    exact hcu.isCompact.of_isClosed_subset (isClosed_tsupport f)
      (closure_minimal (fun z hz ↦ by
        by_contra hn
        exact hz (h0 z hn)) (isClosed_tsupport u))
  have hGi : Integrable G ((volume : Measure ℝ).prod m) := by
    rw [← fixedBoundary_timeEnd_volume_eq]
    exact hp G hG (fun z hz ↦ by simp [G, g, us, (fZero z hz).1, (fZero z hz).2])
  have hHi : Integrable H ((volume : Measure ℝ).prod m) := by
    rw [← fixedBoundary_timeEnd_volume_eq]
    exact hp H hH (fun z hz ↦ by simp [H, g, ut, (fZero z hz).1, (fZero z hz).2])
  have hEi : Integrable E ((volume : Measure ℝ).prod m) := by
    rw [← fixedBoundary_timeEnd_volume_eq]
    exact hp E hE (fun z hz ↦ by simp [E, g, us, ut, (fZero z hz).1, (fZero z hz).2])
  have hAi : Integrable A m := hGi.integral_prod_right
  have hBi : Integrable B := hHi.integral_prod_left
  have hA₀ (t : ℝ) : 0 ≤ A t := integral_nonneg (fun _ ↦ by dsimp [G, g]; positivity)
  have hB₀ (s : ℝ) : 0 ≤ B s := integral_nonneg (fun _ ↦ by dsimp [H, g]; positivity)
  obtain ⟨R, hR, hRbound⟩ := hcu.isBounded.subset_ball_lt 0 (0 : Point)
  have hOut {z : Point} (hz : R ≤ |z.1|) : z ∉ tsupport u := by
    intro hzmem
    have hn : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hRbound hzmem
    have hz' : |z.1| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using norm_fst_le z
    linarith
  have hDerivS (s t : ℝ) : HasDerivAt (fun r ↦ u (r, t)) (us (s, t)) s := by
    have hh₀ : HasDerivAt (fun r : ℝ ↦ (r, t)) ((1, 0) : Point) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    have hh := (hu.differentiable one_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt s hh₀
    simpa [us, stdComplexLineReal_eq, Function.comp_def] using hh
  have hDerivT (s t : ℝ) : HasDerivAt (fun r ↦ u (s, r)) (ut (s, t)) t := by
    have hh₀ : HasDerivAt (fun r : ℝ ↦ (s, r)) ((0, 1) : Point) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    have hh := (hu.differentiable one_ne_zero (s, t)).hasFDerivAt.comp_hasDerivAt t hh₀
    simpa [ut, stdComplexLineImag_eq, Function.comp_def] using hh
  have hA (z : Point) : g z ≤ A z.2 := by
    have hh : Continuous (fun s : ℝ ↦ G (s, z.2)) := hG.comp (continuous_id.prodMk continuous_const)
    have hInt : Integrable (fun s : ℝ ↦ G (s, z.2)) := by
      refine (integrableOn_iff_integrable_of_support_subset (s := Icc (-R) R) ?_).1
        (hh.continuousOn.integrableOn_compact isCompact_Icc)
      intro s hs'
      by_contra hn
      have hR' : R ≤ |s| := by
        by_contra! h''
        exact hn (abs_le.mp h''.le)
      rcases fZero (s, z.2) (hOut hR') with ⟨h0, h1⟩
      exact hs' (by simp [G, g, us, h0, h1])
    have hSlice := fixedBoundary_norm_sq_sub_le_sliceIntegral (w := fun s ↦ u (s, z.2))
      (fun s ↦ hDerivS s z.2) (hs.comp (continuous_id.prodMk continuous_const))
      (-R) z.1 (subset_univ _) hInt.integrableOn
    rw [setIntegral_univ] at hSlice
    have hzero := (fZero (-R, z.2) (hOut (by simp [abs_of_pos hR]))).1
    simpa [g, A, G, hzero, Real.norm_of_nonneg (sq_nonneg ‖u z‖)] using hSlice
  have hB (z : Point) (hz : z.2 ∈ Width) : g z ≤ B z.1 := by
    let j (t : ℝ) := g (z.1, t) + ‖ut (z.1, t)‖ ^ 2
    have hg' : Continuous (fun t : ℝ ↦ g (z.1, t)) := hg.comp (continuous_const.prodMk continuous_id)
    have ht' : Continuous (fun t : ℝ ↦ ut (z.1, t)) := ht.comp (continuous_const.prodMk continuous_id)
    have hj : Continuous j := hg'.add (ht'.norm.pow 2)
    have hjI : Integrable j m := hj.continuousOn.integrableOn_compact isCompact_Icc
    let c := ∫ t : ℝ, j t ∂m
    have hPoint (r : ℝ) (hr : r ∈ Width) : g z ≤ g (z.1, r) + c := by
      have hQ : Set.uIoc r z.2 ⊆ Width := uIoc_subset_uIcc.trans (uIcc_subset_Icc hr hz)
      have h := fixedBoundary_norm_sq_sub_le_sliceIntegral (w := fun t ↦ u (z.1, t))
        (fun t ↦ hDerivT z.1 t) ht' r z.2 hQ hjI
      change ‖g z - g (z.1, r)‖ ≤ c at h
      rw [Real.norm_eq_abs] at h
      linarith only [(le_abs_self _).trans h]
    have hgi : Integrable (fun t : ℝ ↦ g (z.1, t)) m :=
      hg'.continuousOn.integrableOn_compact isCompact_Icc
    have hi := setIntegral_mono_on (s := Width) (f := fun _ ↦ g z)
      (g := fun r ↦ g (z.1, r) + c) (integrableOn_const (by simp))
      (hgi.add (integrableOn_const (by simp))) measurableSet_Icc hPoint
    rw [fixedBoundary_timeEnd_integral_const_width, integral_add hgi (integrableOn_const (by simp)),
      fixedBoundary_timeEnd_integral_const_width] at hi
    have he : B z.1 = (∫ r : ℝ, g (z.1, r) ∂m) + c := by
      change (∫ r : ℝ, H (z.1, r) ∂m) = _
      rw [← integral_add hgi hjI]
      apply integral_congr_ae (Eventually.of_forall (fun r ↦ ?_))
      dsimp [H, j]; ring
    exact hi.trans_eq he.symm
  have hAeq : (∫ t, A t ∂m) = ∫ z, G z ∂(volume : Measure ℝ).prod m :=
    (integral_prod_symm G hGi).symm
  have hBeq : (∫ s, B s) = ∫ z, H z ∂(volume : Measure ℝ).prod m :=
    (integral_prod H hHi).symm
  have hAB : Integrable (fun z : Point ↦ B z.1 * A z.2) ((volume : Measure ℝ).prod m) :=
    hBi.mul_prod hAi
  have hI4 : Integrable (fun z ↦ ‖u z‖ ^ 4) ((volume : Measure ℝ).prod m) := by
    rw [← fixedBoundary_timeEnd_volume_eq]
    exact hp _ (hu.continuous.norm.pow 4) (fun z hz ↦ by simp [(fZero z hz).1])
  have hBound : (∫ z, ‖u z‖ ^ 4 ∂(volume : Measure ℝ).prod m) ≤
      ∫ z : Point, B z.1 * A z.2 ∂(volume : Measure ℝ).prod m := by
    apply integral_mono_ae hI4 hAB
    rw [← fixedBoundary_timeEnd_volume_eq]
    change ∀ᵐ z ∂volume.restrict S, ‖u z‖ ^ 4 ≤ B z.1 * A z.2
    rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)]
    exact Eventually.of_forall (fun z hz ↦ by
      have hgg : 0 ≤ g z := sq_nonneg _
      rw [show ‖u z‖ ^ 4 = g z * g z from by dsimp [g]; ring]
      exact mul_le_mul (hB z hz.2) (hA z) hgg (hB₀ z.1))
  rw [integral_prod_mul, hAeq, hBeq] at hBound
  have hGI := integral_mono hGi hEi (fun z ↦ by dsimp [E, G]; linarith only [sq_nonneg ‖ut z‖])
  have hHI := integral_mono hHi (hEi.const_mul 2) (fun z ↦ by
    dsimp [E, H, Pi.mul_apply]
    nlinarith only [sq_nonneg ‖ut z‖, sq_nonneg ‖us z‖])
  rw [integral_const_mul] at hHI
  have hG₀ : 0 ≤ ∫ z, G z ∂(volume : Measure ℝ).prod m := integral_nonneg (fun z ↦ by dsimp [G, g]; positivity)
  have hE₀ : 0 ≤ ∫ z, E z ∂(volume : Measure ℝ).prod m := integral_nonneg (fun z ↦ by dsimp [E, g]; positivity)
  rw [← fixedBoundary_timeEnd_volume_eq] at hBound hHI hGI hG₀ hE₀
  exact hBound.trans ((mul_le_mul hHI hGI hG₀ (by positivity)).trans_eq (by
    change _ = 2 * (∫ z in S, E z) ^ 2
    ring))

/-- The uniform fourth-power bound in the original fibre norm. The use of
finite dimensionality is only equivalence to a Hilbert fibre norm. -/
theorem exists_cobordismFixedBoundary_timeEnd_sobolevFour
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ B > (0 : ℝ), ∀ u : Point → V, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ z in S, ‖u z‖ ^ 4) ≤ B *
        (∫ z in S, ‖u z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy u z) ^ 2 := by
  classical
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let a := 1 + ‖e.toContinuousLinearMap‖
  let b := 1 + ‖e.symm.toContinuousLinearMap‖
  have hNorm (v : V) : ‖e v‖ ≤ a * ‖v‖ :=
    (e.toContinuousLinearMap.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by dsimp [a]; linarith) (norm_nonneg _))
  have hNorm' (v : V) : ‖v‖ ≤ b * ‖e v‖ := by
    have h := e.symm.toContinuousLinearMap.le_opNorm (e v)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (norm_nonneg _))
  refine ⟨b ^ 4 * (2 * a ^ 4), by dsimp [a, b]; positivity, fun u hu hcu ↦ ?_⟩
  let v := e ∘ u
  let E (z : Point) := ‖u z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy u z
  let F (z : Point) := ‖v z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy v z
  have hv : ContDiff ℝ 1 v := e.contDiff.comp hu
  have hcv : HasCompactSupport v := hcu.comp_left e.map_zero
  have hderiv (z : Point) (d : Point) : fderiv ℝ v z d = e (fderiv ℝ u z d) :=
    DFunLike.congr_fun (e.toContinuousLinearMap.hasFDerivAt.comp z ((hu.differentiable one_ne_zero z).hasFDerivAt)).fderiv d
  have point₄ (z : Point) : ‖u z‖ ^ 4 ≤ b ^ 4 * ‖v z‖ ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hNorm' (u z)) _
  have pointE (z : Point) : F z ≤ a ^ 2 * E z := by
    have hsq (w : V) : ‖e w‖ ^ 2 ≤ a ^ 2 * ‖w‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hNorm w) _
    dsimp only [E, F, cobordismFixedBoundary_timeEndDerivativeEnergy]
    rw [hderiv, hderiv]
    change ‖e (u z)‖ ^ 2 + (_ + _) ≤ _
    nlinarith only [hsq (u z), hsq (fderiv ℝ u z ds), hsq (fderiv ℝ u z dt)]
  have int₄ {W : Type} [NormedAddCommGroup W] (w : Point → W) (hw : Continuous w)
      (hc : HasCompactSupport w) : IntegrableOn (fun z ↦ ‖w z‖ ^ 4) S := by
    have H : Continuous (fun z ↦ ‖w z‖ ^ 4) := hw.norm.pow 4
    exact (H.integrable_of_hasCompactSupport
      (hc.norm.comp_left (g := fun r : ℝ ↦ r ^ 4) (by norm_num))).integrableOn
  have intE {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      (w : Point → W) (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) :
      IntegrableOn (fun z ↦ ‖w z‖ ^ 2 + cobordismFixedBoundary_timeEndDerivativeEnergy w z) S := by
    have hi (d : Point) : Integrable (fun z ↦ ‖fderiv ℝ w z d‖ ^ 2) :=
      ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_norm_sq_of_hasCompactSupport
        (hc.fderiv_apply ℝ d)
    exact ((hw.continuous.integrable_norm_sq_of_hasCompactSupport hc).add ((hi ds).add (hi dt))).integrableOn
  have h4 := integral_mono (int₄ u hu.continuous hcu) ((int₄ v hv.continuous hcv).const_mul (b ^ 4)) point₄
  have hE := integral_mono (intE v hv hcv) ((intE u hu hcu).const_mul (a ^ 2)) pointE
  rw [integral_const_mul] at h4 hE
  have hF₀ : 0 ≤ ∫ z in S, F z := integral_nonneg (fun z ↦ by
    dsimp [F, cobordismFixedBoundary_timeEndDerivativeEnergy]; positivity)
  have H := fixedBoundary_timeEnd_sobolevFour_hilbert v hv hcv
  change (∫ z in S, ‖u z‖ ^ 4) ≤ _ at h4
  have hSQ := pow_le_pow_left₀ hF₀ hE 2
  exact h4.trans (mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left hSQ (by norm_num)))
    (by positivity)) |>.trans_eq (by change _ = b ^ 4 * (2 * a ^ 4) * (∫ z in S, E z) ^ 2; ring)

end JainFirst.Pairwise

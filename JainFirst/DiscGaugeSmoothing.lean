module

public import TauCeti.LinearAlgebra.TotallyReal.Loop
public import TauCeti.Topology.Circle.Degree
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.LinearAlgebra.TotallyReal.Finrank

/-!
# Smoothing gauges for totally real disc boundaries

Smoothness of the boundary planes is expressed through projection along their imaginary
images. A smooth approximation to a continuous disc gauge is corrected along the circle by
projecting onto the target planes and extending complex linearly from the source planes.
-/

public noncomputable section

open Complex Filter Metric Set TauCeti
open ContinuousLinearMap

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A C¹ loop of maximal totally real planes, expressed by the projections onto the planes
along their imaginary images. The differentiability is taken on the unit circle. -/
@[expose]
def IsC1TotallyRealBoundary (Λ : Circle → Submodule ℝ E) : Prop :=
  ∃ P : ℂ → E →L[ℝ] E, ContDiffOn ℝ 1 P (sphere 0 1) ∧
    ∀ z : Circle, ∃ h : IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) (Λ z),
      (P z.val).toLinearMap = (Λ z).projection
        ((Λ z).map ((LinearMap.lsmul ℂ E I).restrictScalars ℝ)) h.isCompl

private abbrev imagL : E →ₗ[ℝ] E := (LinearMap.lsmul ℂ E I).restrictScalars ℝ

private theorem imagL_apply (x : E) : imagL x = I • x := rfl

private theorem imagL_sq : imagL.comp imagL = -(LinearMap.id : E →ₗ[ℝ] E) := by
  ext x
  change I • (I • x) = -x
  rw [smul_smul, I_mul_I, neg_one_smul]

private theorem imagL_injective : Function.Injective (imagL (E := E)) := by
  intro x y h
  have hh := congrArg imagL h
  change I • (I • x) = I • (I • y) at hh
  simpa only [smul_smul, I_mul_I, neg_one_smul, neg_inj] using hh

private def complexPartL : (E →L[ℝ] E) →L[ℝ] E →L[ℂ] E :=
  { toFun := complexLinearPart
    map_add' := complexLinearPart_add
    map_smul' := complexLinearPart_smul
    cont := continuous_complexLinearPart }

private def correctL (P Q : E →L[ℝ] E) : (E →L[ℂ] E) →L[ℝ] E →L[ℂ] E :=
  (2 : ℝ) • complexPartL.comp ((compL ℝ E E E Q).comp
    (((compL ℝ E E E).flip P).comp (restrictScalarsL ℂ E E ℝ ℝ)))

private theorem correctL_apply (P Q : E →L[ℝ] E) (A : E →L[ℂ] E) (x : E) :
    correctL P Q A x = Q (A (P x)) - I • Q (A (P (I • x))) := by
  change (2 : ℝ) • (Q.comp ((A.restrictScalars ℝ).comp P)).complexLinearPart x = _
  rw [ContinuousLinearMap.complexLinearPart_apply]
  simp only [comp_apply, coe_restrictScalars']
  module

private theorem contDiffOn_correctL {P Q : ℂ → E →L[ℝ] E} {s : Set ℂ}
    (hP : ContDiffOn ℝ 1 P s) (hQ : ContDiffOn ℝ 1 Q s) :
    ContDiffOn ℝ 1 (fun z ↦ correctL (P z) (Q z)) s := by
  unfold correctL
  have h₁ := (contDiffOn_const (c := compL ℝ E E E)).clm_apply hQ
  have h₂ := (contDiffOn_const (c := (compL ℝ E E E).flip)).clm_apply hP
  exact (contDiffOn_const.clm_comp
    (h₁.clm_comp (h₂.clm_comp contDiffOn_const))).const_smul _

private theorem correctL_map_le {L M : Submodule ℝ E} {P Q : E →L[ℝ] E}
    (hL : IsMaximalTotallyReal imagL L) (hM : IsMaximalTotallyReal imagL M)
    (hP : P.toLinearMap = L.projection (L.map imagL) hL.isCompl)
    (hQ : Q.toLinearMap = M.projection (M.map imagL) hM.isCompl) (A : E →L[ℂ] E) :
    L.map ((correctL P Q A).restrictScalars ℝ).toLinearMap ≤ M := by
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  change correctL P Q A x ∈ M
  rw [correctL_apply]
  have hPx : P x = x := (LinearMap.congr_fun hP x).trans
    (L.projection_apply_of_mem_left hL.isCompl hx)
  have hPi : P (I • x) = 0 := (LinearMap.congr_fun hP (I • x)).trans
    (hL.projection_map_of_mem hx)
  rw [hPx, hPi, map_zero, map_zero, smul_zero, sub_zero]
  change Q.toLinearMap (A x) ∈ M
  rw [hQ]
  exact M.projection_apply_mem hM.isCompl _

private theorem correctL_eq_of_map {L M : Submodule ℝ E} {P Q : E →L[ℝ] E}
    (hL : IsMaximalTotallyReal imagL L) (hM : IsMaximalTotallyReal imagL M)
    (hP : P.toLinearMap = L.projection (L.map imagL) hL.isCompl)
    (hQ : Q.toLinearMap = M.projection (M.map imagL) hM.isCompl)
    (A : E →L[ℂ] E) (hA : L.map (A.restrictScalars ℝ).toLinearMap ≤ M) :
    correctL P Q A = A := by
  have hfix (x : E) : Q (A (P x)) = A (P x) := by
    have hPx : P x ∈ L := (LinearMap.congr_fun hP x).symm ▸
      L.projection_apply_mem hL.isCompl x
    exact (LinearMap.congr_fun hQ _).trans (M.projection_apply_of_mem_left hM.isCompl
      (hA (Submodule.mem_map_of_mem hPx)))
  ext x
  rw [correctL_apply, hfix, hfix, ← map_smul, ← map_sub]
  apply congrArg A
  have hx := hL.sub_map_projection_map imagL_sq x
  change P.toLinearMap x - I • P.toLinearMap (I • x) = x
  simpa only [hP, imagL_apply] using hx

private def radialCircle (z : ℂ) : ℂ := ‖z‖⁻¹ • z

private theorem radialCircle_mem {z : ℂ} (hz : z ≠ 0) : radialCircle z ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, radialCircle, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

private theorem radialCircle_eq {z : ℂ} (hz : z ∈ sphere 0 1) : radialCircle z = z := by
  simp [radialCircle, mem_sphere_zero_iff_norm.1 hz]

private def centerBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩

private def extendCorrection (f : ℂ → E) (z : ℂ) : E :=
  (1 - centerBump z : ℝ) • f (radialCircle z)

private theorem extendCorrection_eq {f : ℂ → E} {z : ℂ} (hz : z ∈ sphere 0 1) :
    extendCorrection f z = f z := by
  have h := centerBump.zero_of_le_dist (x := z) (by
    rw [dist_zero_right, mem_sphere_zero_iff_norm.1 hz]
    norm_num [centerBump])
  simp [extendCorrection, radialCircle_eq hz, h]

private theorem contDiff_extendCorrection {f : ℂ → E} (hf : ContDiffOn ℝ 1 f (sphere 0 1)) :
    ContDiff ℝ 1 (extendCorrection f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) centerBump.rIn_pos] with w hw
    simp [extendCorrection, centerBump.one_of_mem_closedBall (ball_subset_closedBall hw)]
  · have hrad : ContDiffOn ℝ 1 radialCircle ({0}ᶜ : Set ℂ) := by
      intro w hw
      have hw' : w ≠ 0 := hw
      exact (((contDiffAt_norm ℝ hw').inv (norm_ne_zero_iff.2 hw')).smul
        contDiffAt_id).contDiffWithinAt
    have hc := hf.comp hrad (fun _ hw ↦ radialCircle_mem hw)
    exact ((contDiffAt_const.sub centerBump.contDiffAt).smul
      ((hc z hz).contDiffAt (isOpen_compl_singleton.mem_nhds hz)))

private theorem norm_extendCorrection_le {f : ℂ → E} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ z ∈ sphere 0 1, ‖f z‖ ≤ B) (z : ℂ) : ‖extendCorrection f z‖ ≤ B := by
  by_cases hz : z = 0
  · subst z
    simp [extendCorrection, centerBump.one_of_mem_closedBall
      (mem_closedBall_self centerBump.rIn_pos.le), hB]
  · rw [extendCorrection, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 centerBump.le_one)]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ centerBump.nonneg) (norm_nonneg _)).trans
      (by simpa using hf _ (radialCircle_mem hz))

private def retractDisc (z : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (le_max_left _ _))),
      inv_mul_eq_div, div_le_one (zero_lt_one.trans_le (le_max_left _ _))]
    exact le_max_right _ _⟩

private theorem continuous_retractDisc : Continuous retractDisc := by
  apply Continuous.subtype_mk
  exact ((continuous_const.max continuous_norm).inv₀
    (fun _ ↦ (zero_lt_one.trans_le (le_max_left _ _)).ne')).smul continuous_id

private theorem retractDisc_eq {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (retractDisc z : ℂ) = z := by
  simp [retractDisc, max_eq_left (mem_closedBall_zero_iff.1 hz)]

private theorem isUnit_iff_invertible (T : E →L[ℂ] E) : IsUnit T ↔ T.IsInvertible := by
  refine ⟨fun h ↦ ⟨ContinuousLinearEquiv.unitsEquiv ℂ E h.unit, h.unit_spec⟩, ?_⟩
  rintro ⟨e, rfl⟩
  exact (ContinuousLinearEquiv.unitsEquiv ℂ E).symm e |>.isUnit

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- An extending continuous complex-linear gauge between two C¹ totally real boundaries
can be chosen C¹ on the closed disc, with the same action on the boundary planes. -/
theorem exists_contDiff_gauge_of_continuous {Λ₁ Λ₂ : Circle → Submodule ℝ E}
    (h₁ : IsC1TotallyRealBoundary Λ₁) (h₂ : IsC1TotallyRealBoundary Λ₂)
    {G : ℂ → E →L[ℂ] E} (hG : ContinuousOn G (closedBall 0 1))
    (hInv : ∀ z ∈ closedBall 0 1, (G z).IsInvertible)
    (hmap : ∀ z : Circle, Λ₂ z = (Λ₁ z).map ((G z.val).restrictScalars ℝ).toLinearMap) :
    ∃ A : ℂ → E →L[ℂ] E, ContDiff ℝ 1 A ∧
      (∀ z ∈ closedBall 0 1, (A z).IsInvertible) ∧
      ∀ z : Circle, Λ₂ z = (Λ₁ z).map ((A z.val).restrictScalars ℝ).toLinearMap := by
  obtain ⟨P, hP, hp⟩ := h₁
  obtain ⟨Q, hQ, hq⟩ := h₂
  let K (z : ℂ) := correctL (P z) (Q z)
  have hK : ContDiffOn ℝ 1 K (sphere 0 1) := contDiffOn_correctL hP hQ
  have hn : ContinuousOn (fun z ↦ ‖K z‖) (sphere 0 1) :=
    continuous_norm.comp_continuousOn' (f := K) hK.continuousOn
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn hn).bddAbove
  let B := max M 0
  have hB : 0 ≤ B := le_max_right _ _
  have hKB (z : ℂ) (hz : z ∈ sphere 0 1) : ‖K z‖ ≤ B :=
    (hM ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have hCompact := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hG
  obtain ⟨δ, hδ, hthick⟩ := hCompact.exists_thickening_subset_open
      (Units.isOpen (R := E →L[ℂ] E))
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact (isUnit_iff_invertible _).2 (hInv z hz))
  let ε := δ / (B + 2)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have heq : (B + 1) * ε + ε = δ := calc
    _ = (B + 2) * ε := by ring
    _ = _ := mul_div_cancel₀ δ (by positivity : (B + 2) ≠ 0)
  have hc := (continuousOn_iff_continuous_domRestrict.1 hG).comp continuous_retractDisc
  obtain ⟨H, hH, hclose, -⟩ := hc.exists_contDiff_approx 1 continuous_const (fun _ ↦ hε)
  have hdist (z : ℂ) (hz : z ∈ closedBall 0 1) : ‖H z - G z‖ < ε := by
    simpa only [dist_eq_norm, Function.comp_apply, Set.domRestrict_apply, retractDisc_eq hz]
      using hclose z
  let f := fun z ↦ K z (H z) - H z
  have hf : ContDiffOn ℝ 1 f (sphere 0 1) :=
    (hK.clm_apply hH.contDiffOn).sub hH.contDiffOn
  have hfB (z : ℂ) (hz : z ∈ sphere 0 1) : ‖f z‖ ≤ (B + 1) * ε := by
    obtain ⟨hL, hPr⟩ := hp ⟨z, hz⟩
    obtain ⟨hN, hQr⟩ := hq ⟨z, hz⟩
    have hKG : K z (G z) = G z :=
      correctL_eq_of_map hL hN hPr hQr _ (le_of_eq (hmap ⟨z, hz⟩).symm)
    have hdiff : f z = K z (H z - G z) - (H z - G z) := by simp [f, map_sub, hKG]
    have hd := (hdist z (sphere_subset_closedBall hz)).le
    calc
      _ = ‖K z (H z - G z) - (H z - G z)‖ := congrArg norm hdiff
      _ ≤ ‖K z (H z - G z)‖ + ‖H z - G z‖ := norm_sub_le _ _
      _ ≤ B * ε + ε :=
        add_le_add ((le_opNorm _ _).trans (mul_le_mul (hKB z hz) hd (norm_nonneg _) hB)) hd
      _ = _ := by ring
  let A := fun z ↦ extendCorrection f z + H z
  have hA : ContDiff ℝ 1 A := (contDiff_extendCorrection hf).add hH
  have hi (z : ℂ) (hz : z ∈ closedBall 0 1) : (A z).IsInvertible := by
    have hdistA : dist (A z) (G z) < δ := by
      rw [dist_eq_norm, show A z - G z = extendCorrection f z + (H z - G z) by
        simp [A, sub_eq_add_neg, add_assoc], ← heq]
      exact (norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt
        (norm_extendCorrection_le (by positivity) hfB z) (hdist z hz))
    exact (isUnit_iff_invertible _).1
      (hthick (mem_thickening_iff.2 ⟨G z, mem_image_of_mem G hz, hdistA⟩))
  refine ⟨A, hA, hi, fun z ↦ ?_⟩
  have hAz : A z = K z (H z) := by simp [A, extendCorrection_eq z.2, f]
  obtain ⟨hL, hPr⟩ := hp z
  obtain ⟨hN, hQr⟩ := hq z
  have hle : (Λ₁ z).map ((A z).restrictScalars ℝ).toLinearMap ≤ Λ₂ z := by
    rw [hAz]
    exact correctL_map_le hL hN hPr hQr _
  obtain ⟨e, he⟩ := hi z (sphere_subset_closedBall z.2)
  have hmax := hL.map_linearEquiv e.toLinearEquiv
  rw [show ((e.toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ) =
      ((A z).restrictScalars ℝ).toLinearMap from congrArg
        (fun T : E →L[ℂ] E ↦ (T.restrictScalars ℝ).toLinearMap) he] at hmax
  exact (Submodule.eq_of_le_of_finrank_le hle
    ((hN.finrank_eq_half (imagL_injective.comp Subtype.val_injective)).trans
      (hmax.finrank_eq_half (imagL_injective.comp Subtype.val_injective)).symm).le).symm

end JainFirst.DiscSobolev

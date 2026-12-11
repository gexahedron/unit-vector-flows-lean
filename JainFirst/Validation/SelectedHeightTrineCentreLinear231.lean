module

public import JainFirst.Unconditional.DiscResidual.Flow
public import JainFirst.Unconditional.DiscResidual.Pointwise
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWMeasuredCentreProfile
public import JainFirst.Pairwise.TrineHeightFlowStructure
public import JainFirst.Pairwise.TrineKleinHilbertHeightStationary
public import JainFirst.Floer.ScaledStripData
import all JainFirst.Unconditional.DiscResidual.Flow
import all JainFirst.Unconditional.DiscResidual.Tame
import all JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore
import all JainFirst.Native.NativeDiscFacePreglueFibre
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic

/-!
# Linear centre error at both original trine ends

Adapt the native estimates of DiscResidual.Flow, DiscResidual.Pointwise,
CompletedFaceMeasuredCentreProfile and RetainedJointOriginalDiscWMeasuredCentreProfile.
The additional observation specific to the selected height family is
that the actual transported defect vanishes on the entire exterior time
half-line. Taylor control in time can be taken to fourth order on its square.
Unit scale appears only in a scalar integrable envelope, not in any chart.
-/

public noncomputable section

open Bundle Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology
namespace JainFirst.Unconditional.DiscResidual
open JainFirst.Floer JainFirst.Floer.V4
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem flat_deriv_on231 {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : EqOn f (fun _ ↦ 0) U) : EqOn (deriv f) (fun _ ↦ 0) U := by
  intro x hx
  apply deriv_of_notMem_tsupport
  rw [notMem_tsupport_iff_eventuallyEq]
  exact Filter.mem_of_superset (hU.mem_nhds hx) (fun _ h ↦ hf h)

private theorem flat_jet_four_bound231 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {U : Set ℝ} (hU : IsOpen U) (hzero : EqOn f (fun _ ↦ 0) U)
    {t₀ B : ℝ} (hcl : t₀ ∈ closure U) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv (deriv (deriv (deriv f))) x‖ ≤ B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f t ≤ B * (t - t₀) ^ 4 := by
  obtain ⟨hd₁, hc₁⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨hd₂, hc₂⟩ := contDiff_infty_iff_deriv.mp hc₁
  obtain ⟨hd₃, hc₃⟩ := contDiff_infty_iff_deriv.mp hc₂
  have hd₄ := (contDiff_infty_iff_deriv.mp hc₃).1
  have hz₁ := flat_deriv_on231 hU hzero
  have hz₂ := flat_deriv_on231 hU hz₁
  have hz₃ := flat_deriv_on231 hU hz₂
  let r : ℝ := ‖t - t₀‖
  have hr : 0 ≤ r := norm_nonneg _
  let I := Icc (0 : ℝ) 1 ∩ closedBall t₀ r
  have hconv : Convex ℝ I := (convex_Icc _ _).inter (convex_closedBall _ _)
  have h₀ : t₀ ∈ I := ⟨ht₀, mem_closedBall_self hr⟩
  have h₁ : t ∈ I := ⟨ht, by rw [mem_closedBall, dist_eq_norm]; exact le_rfl⟩
  have step : ∀ {g : ℝ → ℝ} {C : ℝ}, Differentiable ℝ g →
      EqOn g (fun _ ↦ 0) U → (∀ x ∈ I, ‖deriv g x‖ ≤ C) →
      ∀ x ∈ I, ‖g x‖ ≤ C * r := by
    intro g C hg hz hb x hx
    have hpos := (norm_nonneg _).trans (hb t₀ h₀)
    have hg0 : g t₀ = 0 := hz.closure hg.continuous continuous_const hcl
    have h := hconv.norm_image_sub_le_of_norm_deriv_le (f := g)
      (fun y _ ↦ hg y) hb h₀ hx
    rw [hg0, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (show ‖x - t₀‖ ≤ r from by rw [← dist_eq_norm]; exact hx.2) hpos)
  have h3 := step hd₄ hz₃ (C := B) (fun x hx ↦ hB x hx.1)
  have h2 := step hd₃ hz₂ h3
  have h1 := step hd₂ hz₁ h2
  have h := step hd₁ hzero h1 t h₁
  calc
    f t ≤ ‖f t‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ B * r * r * r * r := h
    _ = B * (t - t₀) ^ 4 := by
      rw [show B * r * r * r * r = B * (r ^ 2) ^ 2 by ring]
      unfold r
      rw [Real.norm_eq_abs, sq_abs]
      ring

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (A : StripData form)

omit [CompactSpace M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] in
private theorem joint_time_deriv231 {g : TangentBundle I M → ℝ → ℝ}
    (hg : ContMDiff (I.tangent.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (Function.uncurry g)) :
    ContMDiff (I.tangent.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (Function.uncurry (fun v ↦ deriv (g v))) := by
  have hev : ContMDiff 𝓘(ℝ, ℝ →L[ℝ] ℝ) 𝓘(ℝ) ∞ (fun L : ℝ →L[ℝ] ℝ ↦ L 1) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contMDiff
  have h := fun z ↦ (hg z).fderiv_right (n := ∞) (by simp)
  exact hev.comp (fun z ↦ h z)

private theorem compact_flat_flow_bound231 (hω : form.IsNondegenerate)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {U : Set ℝ}
    (hU : IsOpen U) (hcl : t₀ ∈ closure U)
    (hflat : ∀ v : TangentBundle I M, ∀ t ∈ U, flowDefect A t₀ t v = 0)
    {S : Set (TangentBundle I M)} (hS : IsCompact S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      flowDefectSq A t₀ v t ≤ K * (t - t₀) ^ 4 := by
  have h₀ := contMDiff_flowDefectSq A hω t₀
  have h₁ := joint_time_deriv231 h₀
  have h₂ := joint_time_deriv231 h₁
  have h₃ := joint_time_deriv231 h₂
  have h₄ := joint_time_deriv231 h₃
  obtain ⟨B, hB⟩ := (hS.prod (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn
    h₄.continuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun v hv t ht ↦ ?_⟩
  refine flat_jet_four_bound231 (contDiff_flowDefectSq A hω t₀ v) hU ?_ hcl ht₀ ?_ ht
  · intro x hx
    unfold flowDefectSq
    rw [hflat v x hx]
    exact tameNormSq_zero A _ _
  · intro x hx
    exact (hB (v,x) ⟨hv,hx⟩).trans (le_max_left _ _)

/-- Fourth order in time for the squared defect, on every direction of
the same disc and in the actual strip metric. -/
theorem exists_disc_flowDefect_bound_flat231 (hω : form.IsNondegenerate)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {U : Set ℝ}
    (hU : IsOpen U) (hcl : t₀ ∈ closure U)
    (hflat : ∀ v : TangentBundle I M, ∀ t ∈ U, flowDefect A t₀ t v = 0)
    {D : ℂ → M} (hD : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ D closedDisc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ closedDisc, ∀ a : ℂ, ∀ t ∈ Icc (0 : ℝ) 1,
      flowDefectSq A t₀ ⟨D w, mfderivWithin 𝓘(ℝ, ℂ) I D closedDisc w a⟩ t ≤
        K * ‖a‖ ^ 2 * (t - t₀) ^ 4 := by
  obtain ⟨K, hK, hb⟩ := compact_flat_flow_bound231 A hω ht₀ hU hcl hflat
    (isCompact_discTangentImage hD)
  refine ⟨K, hK, fun w hw a t ht ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : mfderivWithin 𝓘(ℝ, ℂ) I D closedDisc w 0 = (0 : ℝ) • (0 : TangentSpace I (D w)) :=
      by rw [map_zero, zero_smul]
    rw [h0, flowDefectSq_smul]
    simp
  · have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hae : a = ‖a‖ • ((‖a‖⁻¹ : ℝ) • a) := by
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have he : ‖(‖a‖⁻¹ : ℝ) • a‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
    rw [hae, map_smul, flowDefectSq_smul]
    have h := hb _ (mem_discTangentImage D hw he) t ht
    rw [← hae]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg ‖a‖)).trans_eq (by ring)

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_disc_flowDefect_bound_flat231' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_disc_flowDefect_bound_flat231

end JainFirst.Unconditional.DiscResidual

open Bundle Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.NativeDiscFacePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}

/-- Unit-scale profile as a majorant only. The insertion and the flow
use the original positive ε at every point. -/
theorem exists_residualNorm_le_linear_unit_profile231 (hω : form.IsNondegenerate) (d : AttachedDisc x upper)
    (hd : d.disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper)))
    {U : Set ℝ} (hU : IsOpen U) (hcl : sideTime upper ∈ closure U)
    (hflat : ∀ v : TangentBundle I M, ∀ t ∈ U, flowDefect A (sideTime upper) t v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ z ∈ Floer.openStrip,
      residualNorm A (compactifiedMap hω d node hε) z ≤
        C * ε * profile 1 (sideCoordinate upper node z) := by
  set t₀ := sideTime upper with ht₀def
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := by
    rw [ht₀def, sideTime]
    split_ifs <;> simp
  obtain ⟨K₁, hK₁, hdef⟩ := exists_disc_flowDefect_bound_flat231 A hω ht₀ hU hcl
    hflat d.disc.smooth
  obtain ⟨K₂, hK₂, htr⟩ := exists_disc_flowTransport_bound A hω t₀ d.disc.smooth
  obtain ⟨c, hc, htrans⟩ := exists_fderiv_discCoordinate_transition_bound
  refine ⟨2 * Real.sqrt K₁ + 2 * c * Real.sqrt K₂, by positivity, ?_⟩
  intro node ε hε hε1 z hz
  have hzc : z ∈ Floer.closedStrip := openStrip_subset_closedStrip hz
  have ht : z.2 ∈ Icc (0 : ℝ) 1 := hzc
  set ζ := sideCoordinate upper node z with hζ
  have hprof0 : 0 ≤ profile 1 ζ := profile_sideCoordinate_nonneg upper node zero_le_one hzc
  set q := insertionPoint d node ε z with hq
  set y := markedDiscMap d node ε z with hy
  have hyq : y = d.disc q := rfl
  have hq₁ : q ∈ closedDisc := insertionPoint_mem_closedDisc d node hε hzc
  set Λ := mfderivWithin 𝓘(ℝ, ℂ) I d.disc closedDisc q with hΛ
  set a := insertionDeriv d node ε z (1, 0) with ha
  set b := insertionDeriv d node ε z (0, 1) with hb
  have hbase : residualNorm A (compactifiedMap hω d node hε) z =
      tameNorm A z.2 (chordFlow A t₀ z.2 y)
        (flowTransport A t₀ z.2 ⟨y, Λ a⟩ +
          A.complexStructure.tangentEndomorphism (z.2, chordFlow A t₀ z.2 y)
            (flowTransport A t₀ z.2 ⟨y, Λ b⟩)) := by
    unfold residualNorm
    rw [tameNorm_congr_base (A := A) z.2 (stripMap_compactifiedMap_eq hω d node hε hz),
      stripResidual_compactifiedMap_eq_insertion hω d node hε hz]
  rcases lt_or_ge ‖ζ‖ (1 / 4) with hnear | hfar
  · have hunit : 1 ≤ profile 1 ζ :=
      le_profile_of_lt zero_le_one (sideCoordinate_im_nonneg upper node hzc) hnear
    have hmajor : (2 * Real.sqrt K₁ + 2 * c * Real.sqrt K₂) * ε ≤
        (2 * Real.sqrt K₁ + 2 * c * Real.sqrt K₂) * ε * profile 1 ζ :=
      le_mul_of_one_le_right (by positivity) hunit
    apply le_trans _ hmajor
    rcases lt_or_ge ‖ζ‖ (1 / 8) with hcore | htr8
    · -- the core: the frozen Cauchy–Riemann defect
      have hq₀ : q ∈ openDisc := insertionPoint_mem_openDisc d node hε hz hnear
      have hba : b = Complex.I * a := by
        rw [hb, ha, insertionDeriv_apply, insertionDeriv_apply,
          fderiv_discCoordinate_core_cauchyRiemann upper node hε hzc hcore]
        ring
      have hR : flowTransport A t₀ z.2 ⟨y, Λ a⟩ +
          A.complexStructure.tangentEndomorphism (z.2, chordFlow A t₀ z.2 y)
            (flowTransport A t₀ z.2 ⟨y, Λ b⟩) = flowDefect A t₀ z.2 ⟨y, Λ a⟩ := by
        rw [hba, hΛ, mfderivWithin_I_mul hd hq₀ a]
        rfl
      rw [hbase, hR]
      have hsq := hdef q hq₁ a z.2 ht
      have hna : ‖a‖ ≤ 2 * ε / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) := by
        rw [ha, norm_insertionDeriv_apply]
        exact norm_fderiv_discCoordinate_core_le upper node hε hzc hcore
      have hti : |z.2 - t₀| = ζ.im := abs_sub_sideTime_eq_im upper node hzc
      have him0 : 0 ≤ ζ.im := sideCoordinate_im_nonneg upper node hzc
      have hden : 0 < ζ.re ^ 2 + (ζ.im + ε) ^ 2 := by positivity
      have hbound : tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowDefect A t₀ z.2 ⟨y, Λ a⟩) ≤
          Real.sqrt K₁ * ‖a‖ * |z.2 - t₀| ^ 2 := by
        apply tameNorm_le_of_sq_le A z.2 _ (by positivity)
        have h1 : flowDefectSq A t₀ ⟨y, Λ a⟩ z.2 =
            tameNormSq A z.2 (chordFlow A t₀ z.2 y) (flowDefect A t₀ z.2 ⟨y, Λ a⟩) := rfl
        rw [← h1, mul_pow, mul_pow, Real.sq_sqrt hK₁, sq_abs, ← pow_mul]
        exact hsq
      have hsmall : ζ.im ^ 2 ≤ ζ.re ^ 2 + (ζ.im + ε) ^ 2 := by
        exact (pow_le_pow_left₀ him0 (le_add_of_nonneg_right hε.le) 2).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      have hcancel : ‖a‖ * |z.2 - t₀| ^ 2 ≤ 2 * ε := by
        rw [hti]
        calc
          _ ≤ 2 * ε / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) * ζ.im ^ 2 :=
            mul_le_mul_of_nonneg_right hna (sq_nonneg _)
          _ ≤ 2 * ε / (ζ.re ^ 2 + (ζ.im + ε) ^ 2) * (ζ.re ^ 2 + (ζ.im + ε) ^ 2) :=
            mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = 2 * ε := div_mul_cancel₀ _ hden.ne'
      calc
        _ ≤ Real.sqrt K₁ * ‖a‖ * |z.2 - t₀| ^ 2 := hbound
        _ ≤ Real.sqrt K₁ * (2 * ε) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hcancel (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt K₁ * ε := by ring
        _ ≤ (2 * Real.sqrt K₁ + 2 * c * Real.sqrt K₂) * ε :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hε.le
    · -- the transition region
      obtain ⟨-, hc10, hc01⟩ := htrans upper node ε hε hε1 z hzc htr8
      have hna : ‖a‖ ≤ c * ε := by rw [ha, norm_insertionDeriv_apply]; exact hc10
      have hnb : ‖b‖ ≤ c * ε := by rw [hb, norm_insertionDeriv_apply]; exact hc01
      have hTa : tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowTransport A t₀ z.2 ⟨y, Λ a⟩) ≤
          Real.sqrt K₂ * ‖a‖ := by
        apply tameNorm_le_of_sq_le A z.2 _ (by positivity)
        rw [mul_pow, Real.sq_sqrt hK₂]
        exact htr q hq₁ a z.2 ht
      have hTb : tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowTransport A t₀ z.2 ⟨y, Λ b⟩) ≤
          Real.sqrt K₂ * ‖b‖ := by
        apply tameNorm_le_of_sq_le A z.2 _ (by positivity)
        rw [mul_pow, Real.sq_sqrt hK₂]
        exact htr q hq₁ b z.2 ht
      rw [hbase]
      calc _ ≤ tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowTransport A t₀ z.2 ⟨y, Λ a⟩) +
            tameNorm A z.2 (chordFlow A t₀ z.2 y)
              (A.complexStructure.tangentEndomorphism (z.2, chordFlow A t₀ z.2 y)
                (flowTransport A t₀ z.2 ⟨y, Λ b⟩)) := tameNorm_add_le A z.2 _ _ _
        _ = tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowTransport A t₀ z.2 ⟨y, Λ a⟩) +
            tameNorm A z.2 (chordFlow A t₀ z.2 y) (flowTransport A t₀ z.2 ⟨y, Λ b⟩) := by
            rw [tameNorm_J]
        _ ≤ Real.sqrt K₂ * (c * ε) + Real.sqrt K₂ * (c * ε) := by
            gcongr
            · exact hTa.trans (by gcongr)
            · exact hTb.trans (by gcongr)
        _ = 2 * c * Real.sqrt K₂ * ε := by ring
        _ ≤ (2 * Real.sqrt K₁ + 2 * c * Real.sqrt K₂) * ε :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hε.le
  · -- the far region: the residual vanishes
    have h0 := stripResidual_compactifiedMap_eq_zero hω d node hε hz hfar
    unfold residualNorm
    rw [h0, tameNorm_zero]
    positivity

/-- info: 'JainFirst.Unconditional.DiscResidual.exists_residualNorm_le_linear_unit_profile231' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_residualNorm_le_linear_unit_profile231

end JainFirst.Unconditional.DiscResidual

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue TrineFace DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : C(Sq, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

variable (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

theorem norm_equation_centre_le_unit_envelope231
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hFrame : ∀ z ∈ Floer.openStrip,
      ‖Q.frame 0 z (stripResidual A (Q.map 0) z)‖ ≤ B*residualNorm A (Q.map 0) z)
    (hProfile : ∀ z ∈ Floer.openStrip,
      residualNorm A centre z ≤ C*profile 1 (sideCoordinate side node z)) :
    ‖Q.equation 0‖ ≤ (B*C)*profileLpConst*Real.exp (δ*(|node|+1/4)) := by
  let e := Q.native.chart.sectionMap 0
  have hδ : 0 ≤ δ := Q.native.realized.2.2.2.1.le
  obtain ⟨_,_,_,_,_,_,_,_,_,hPhys,_⟩ := Q.native.realized
  have he : (e : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ*|z.1|) • Q.frame 0 z (stripResidual A (Q.map 0) z) := by
    have hZero : Q.sourceEquiv.symm 0 = 0 := map_zero _
    change (e : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) •
      Q.native.chart.frame (Q.sourceEquiv.symm 0) z
        (stripResidual A (Q.native.chart.map (Q.sourceEquiv.symm 0)) z)
    rw [hZero]
    exact (hPhys 0 Q.native.zero_core).2
  have hbound : ∀ᵐ z ∂ν,
      ‖e z‖ ≤ (B*C)*Real.exp (δ*|z.1|)*profile 1 (sideCoordinate side node z) := by
    filter_upwards [he,Floer.openStrip_ae] with z hez hz
    have hP : residualNorm A (Q.map 0) z ≤ C*profile 1 (sideCoordinate side node z) := by
      rw [Q.map_centre]
      exact hProfile z hz
    rw [hez,norm_smul,Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ ≤ Real.exp (δ*|z.1|)*(B*residualNorm A (Q.map 0) z) :=
        mul_le_mul_of_nonneg_left (hFrame z hz) (Real.exp_nonneg _)
      _ ≤ Real.exp (δ*|z.1|)*(B*(C*profile 1 (sideCoordinate side node z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hB) (Real.exp_nonneg _)
      _ = _ := by ring
  obtain ⟨e',he',hNorm⟩ := exists_stripLp_of_le_weighted_profile side node
    (Lp.memLp e).aestronglyMeasurable (mul_nonneg hB hC) hδ
      (show (0:ℝ) < 1 from zero_lt_one) le_rfl hbound
  have hEq : e' = e := Lp.ext he'
  rw [hEq,Real.sqrt_one,mul_one] at hNorm
  exact Q.equation_zero_norm_le_native.trans hNorm

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_equation_centre_le_unit_envelope231' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_equation_centre_le_unit_envelope231

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology BigOperators

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 Floer.SplitProduct _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {W : RetainedJointOriginalDiscW P δ}

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

theorem actual_height_exterior_time_defect_zero231
    (F : TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters)
    (side : Bool) (v : TangentBundle I₃ TrineProduct)
    (t : ℝ) (ht : t ∉ Ioo (0 : ℝ) 1) :
    flowDefect (F.data aL) (sideTime side) t v = 0 := by
  let s := sideTime side
  let D := F.data aL
  let L := mfderiv I₃ I₃ (chordFlow D s t) v.proj
  let q := chordFlow D s t v.proj
  have hround : D.complexStructure.tangentEndomorphism (t,q) =
      triangleProductStructure.toEndomorphism q := by
    apply F.roundOutsideFree
    intro h
    exact ht (trineHeightFreeRegion_subset_time F.frozenRadius h).1
  have hs : D.complexStructure.tangentEndomorphism (s,v.proj) =
      triangleProductStructure.toEndomorphism v.proj :=
    F.roundBoundary aL side v.proj
  have hcomm : L (D.complexStructure.tangentEndomorphism (s,v.proj) v.2) =
      D.complexStructure.tangentEndomorphism (t,q) (L v.2) := by
    rw [hs,hround]
    exact (prescribedHeight_chordFlow_roundStructure D εL (F.height aL) s t v.proj v.2).symm
  change L v.2 + D.complexStructure.tangentEndomorphism (t,q)
    (L (D.complexStructure.tangentEndomorphism (s,v.proj) v.2)) = 0
  rw [hcomm, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
    add_neg_cancel]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.actual_height_exterior_time_defect_zero231' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actual_height_exterior_time_defect_zero231


/-- The literal marked representative is holomorphic for its prescribed
original time-side value of the same selected datum. -/
private theorem retained_trine_frozen_holomorphic231 (j : (RetainedOriginalTrineDiscCarrier F aL)) :
    (fibreDisc j.2.2).disc.IsHolomorphic
      ((F.data aL).complexStructure.freezeSmooth (sideTime j.2.1)) := by
  have hTime : sideTime j.2.1 = (if j.2.1 then 1 else 0) := rfl
  have hFreeze : (F.data aL).complexStructure.freezeSmooth (sideTime j.2.1) =
      triangleProductStructure := by
    apply SmoothAlmostComplexStructure.ext_almostComplexStructureAt
    intro p
    ext v
    change ((F.data aL).complexStructure.freezeSmooth (sideTime j.2.1)).almostComplexStructureAt p v =
      triangleProductStructure.almostComplexStructureAt p v
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    change ((F.data aL).complexStructure.freezeSmooth (sideTime j.2.1)).toEndomorphism p v =
      triangleProductStructure.toEndomorphism p v
    rw [(F.data aL).freezeSmooth_endomorphism,hTime,F.roundBoundary aL]
  rw [hFreeze]
  exact fibreDisc_holomorphic j.2.2

private theorem actual_height_residual_linear231 (j : RetainedOriginalTrineDiscCarrier F aL) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ z ∈ Floer.openStrip,
      residualNorm (F.data aL)
        (compactifiedMap isSymplectic_trineProductForm.isNondegenerate
          (fibreDisc j.2.2) node hε) z ≤
          C * ε * profile 1 (sideCoordinate j.2.1 node z) := by
  let U : Set ℝ := if j.2.1 then Ioi 1 else Iio 0
  have hU : IsOpen U := by
    unfold U
    split
    · exact isOpen_Ioi
    · exact isOpen_Iio
  have hcl : sideTime j.2.1 ∈ closure U := by
    simp only [U, sideTime]
    split
    · rw [closure_Ioi]; exact le_rfl
    · rw [closure_Iio]; exact le_rfl
  apply exists_residualNorm_le_linear_unit_profile231
    isSymplectic_trineProductForm.isNondegenerate (fibreDisc j.2.2)
    (retained_trine_frozen_holomorphic231 j) hU hcl
  intro v t ht
  apply actual_height_exterior_time_defect_zero231
  intro hi
  unfold U at ht
  split at ht
  · exact hi.2.not_ge (le_of_lt ht)
  · exact hi.1.not_ge (le_of_lt ht)

/-- The original trine carrier, in particular both sides of M₊. Constants
chosen before node and scale. The weight and the physical datum do not change. -/
theorem RetainedJointOriginalUniformFrames.actual_trine_centre_linear231
    (U : RetainedJointOriginalUniformFrames W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : RetainedOriginalTrineDiscCarrier F aL) (node ε : ℝ)
      (hε : 0 < ε), ε ≤ 1 →
      let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
      Q.ActualCentreReadout ∧
        ‖Q.equation 0‖ ≤ C * Real.exp (δ * (|node| + 1 / 4)) * ε := by
  classical
  let : Finite (RetainedOriginalTrineDiscCarrier F aL) := W.trine_carrier_finite
  let : Fintype (RetainedOriginalTrineDiscCarrier F aL) := Fintype.ofFinite _
  choose K hK hk using (fun j : RetainedOriginalTrineDiscCarrier F aL ↦
    actual_height_residual_linear231 j)
  let S := ∑ j : RetainedOriginalTrineDiscCarrier F aL, K j
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ ↦ hK j)
  have hpos : 0 < S + 1 := add_pos_of_nonneg_of_pos hS zero_lt_one
  refine ⟨U.bound * (S+1) * profileLpConst,
    mul_pos (mul_pos U.bound_pos hpos) profileLpConst_pos, ?_⟩
  intro j node ε hε hε₁
  dsimp only
  let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
  have hFrame (z : ℝ × ℝ) (hz : z ∈ Floer.openStrip) :
      ‖Q.frame 0 z (stripResidual (F.data aL) (Q.map 0) z)‖ ≤
        U.bound*residualNorm (F.data aL) (Q.map 0) z := by
    simpa only [residualNorm,tameNorm,tameNormSq] using
      (U.trineFrame j node ε hε 0 (Q.core_subset_region Q.zero_mem_core) z
        (Ioo_subset_Icc_self hz) (stripResidual (F.data aL) (Q.map 0) z)).1
  have hest := Q.norm_equation_centre_le_unit_envelope231 U.bound_pos.le
    (mul_nonneg (hK j) hε.le) hFrame (hk j node ε hε hε₁)
  refine ⟨Q.equation_centre_actual_readback, hest.trans ?_⟩
  have hle : K j ≤ S + 1 := (show K j ≤ S from
    Finset.single_le_sum (fun i _ ↦ hK i) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right zero_le_one)
  calc
    _ = U.bound * K j * profileLpConst * Real.exp (δ*(|node|+1/4)) * ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle U.bound_pos.le)
          profileLpConst_pos.le) (Real.exp_nonneg _)) hε.le

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalUniformFrames.actual_trine_centre_linear231' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalUniformFrames.actual_trine_centre_linear231

end JainFirst.Unconditional.DiscNonlinear

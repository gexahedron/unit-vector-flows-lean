module

public import JainFirst.Pairwise.CobordismFixedBoundaryTraceAngularGauge
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndReference
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndLocalPatch
import Mathlib.Tactic.NoncommRing

/-!
# Actual real moving-plane frames into nonautonomous end models

The angular interpolant carries the two genuine traces separately. Its
conjugate of the actual principal need not constantize the limiting time
path. Instead, the full variable model is retained on the overlap and
extended invertibly across the unused part of the strip.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (V →L[ℝ] V)
local notation "Jet" => (V × V × V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected reference and uncut actual overlap maps on one end. -/
structure CobordismFixedBoundaryTimeEndFrame (positive : Bool) (δ r : ℝ)
    (P : Planes) (J : Point → Endo) where
  depth : ℝ
  planes : Planes
  principal : Point → Endo
  principalContinuous : ContinuousOn principal openStrip
  principalBound : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖principal z‖ ≤ L
  symbol : Lp (Jet →L[ℝ] V) ∞ ν
  symbolExact : ∀ᵐ z ∂ν, ∀ q : Jet, symbol z q = q.2.1 + principal z q.2.2
  invertible : (stripJetOperator δ planes 4 symbol).IsInvertible
  intoModel : Point → Endo
  outOfModel : Point → Endo
  intoSmooth : ContDiffOn ℝ ∞ intoModel ({z | depth < signedStripTailLength (!positive) z} ∩ closedStrip)
  outSmooth : ContDiffOn ℝ ∞ outOfModel ({z | depth < signedStripTailLength (!positive) z} ∩ closedStrip)
  inverse : ∀ z ∈ ({z | depth < signedStripTailLength (!positive) z} ∩ closedStrip),
    LeftInverse (outOfModel z) (intoModel z) ∧ RightInverse (outOfModel z) (intoModel z)
  intertwines : ∀ z ∈ ({z | depth < signedStripTailLength (!positive) z} ∩ closedStrip), ∀ v,
    principal z (intoModel z v) = intoModel z (J z v)
  intoPlanes : ∀ s,
    (depth < signedStripTailLength (!positive) (s,0) → MapsTo (intoModel (s,0)) (P false s) (planes false s)) ∧
    (depth < signedStripTailLength (!positive) (s,1) → MapsTo (intoModel (s,1)) (P true s) (planes true s))
  outPlanes : ∀ s,
    (depth < signedStripTailLength (!positive) (s,0) → MapsTo (outOfModel (s,0)) (planes false s) (P false s)) ∧
    (depth < signedStripTailLength (!positive) (s,1) → MapsTo (outOfModel (s,1)) (planes true s) (P true s))
  frameBound : ∃ B ≥ (0 : ℝ), ∀ z ∈ ({z | depth < signedStripTailLength (!positive) z} ∩ openStrip),
    ‖intoModel z‖ ≤ B ∧ ‖outOfModel z‖ ≤ B
  jetBound : ∃ C ≥ (0 : ℝ), ∀ z ∈ ({z | depth < signedStripTailLength (!positive) z} ∩ openStrip),
    ‖fderiv ℝ intoModel z‖ ≤ C * Real.exp (-r * |z.1|) ∧
    ‖fderiv ℝ outOfModel z‖ ≤ C * Real.exp (-r * |z.1|)

/-- Convert an eventual estimate on the actual longitudinal end to its
usual signed-depth region, which does not depend on the angular coordinate. -/
theorem exists_cobordismFixedBoundary_depth_of_eventually
    (positive : Bool) (p : ℝ → Prop) (h : ∀ᶠ s in tail positive, p s) :
    ∃ R : ℝ, ∀ z : Point, R < signedStripTailLength (!positive) z → p z.1 := by
  cases positive
  · obtain ⟨R, hR⟩ := eventually_atBot.1 h
    exact ⟨-R, fun z hz ↦ hR z.1 (by
      change -R < -z.1 at hz
      linarith)⟩
  · obtain ⟨R, hR⟩ := eventually_atTop.1 h
    exact ⟨R, fun z hz ↦ hR z.1 (by
      change R < z.1 at hz
      linarith)⟩

omit [FiniteDimensional ℝ V] in
private theorem fixedBoundary_conj_close
    (A B J K : Endo) (a L d : ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) (hd : 0 ≤ d)
    (hA : ‖A‖ ≤ 2) (hB : ‖B‖ ≤ 2) (hK : ‖K‖ ≤ L)
    (hA' : ‖A - 1‖ ≤ a) (hB' : ‖B - 1‖ ≤ a)
    (hDiff : ‖J - K‖ ≤ d) : ‖A * J * B - K‖ ≤ 4 * d + 3 * L * a := by
  have h₁ : ‖A * (J - K) * B‖ ≤ 4 * d := calc
    _ ≤ (‖A‖ * ‖J - K‖) * ‖B‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (2 * d) * 2 := mul_le_mul
      (mul_le_mul hA hDiff (norm_nonneg _) (by norm_num)) hB (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have h₂ : ‖(A - 1) * K * B‖ ≤ 2 * L * a := calc
    _ ≤ (‖A - 1‖ * ‖K‖) * ‖B‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (a * L) * 2 := mul_le_mul
      (mul_le_mul hA' hK (norm_nonneg _) ha) hB (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have h₃ : ‖K * (B - 1)‖ ≤ L * a :=
    (norm_mul_le _ _).trans (mul_le_mul hK hB' (norm_nonneg _) hL)
  have hAlg : A * J * B - K = A * (J - K) * B + (A - 1) * K * B + K * (B - 1) := by
    noncomm_ring
  rw [hAlg]
  calc
    _ ≤ ‖A * (J - K) * B‖ + ‖(A - 1) * K * B‖ + ‖K * (B - 1)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 4 * d + 2 * L * a + L * a := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- The uncut overlap presentation is built from the true idempotent
ranges and the invertible time path, with no autonomous-end assumption. -/
theorem exists_cobordismFixedBoundary_timeEndFrame
    (positive : Bool) (δ : ℝ) {r : ℝ} (hr : 0 < r)
    (P Q : Planes) (J J₀ : Point → Endo)
    (Proj : Bool → ℝ → Endo) (ProjZero : Bool → Endo)
    (hP : ∀ b s, (Proj b s).range = P b s) (hQ : ∀ b s, (ProjZero b).range = Q b s)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v) (hQi : ∀ b v, ProjZero b (ProjZero b v) = ProjZero b v)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b))
    (hRate : ∀ b, ∃ C > (0 : ℝ), ∀ᶠ s in tail positive,
      ‖Proj b s - ProjZero b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|))
    (hJ : ContinuousOn J openStrip) (hJ₀ : ContinuousOn J₀ openStrip)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖J z‖ ≤ L)
    (hJ₀b : ∃ L ≥ (0 : ℝ), ∀ z ∈ openStrip, ‖J₀ z‖ ≤ L)
    (hCoeff : ∀ ε > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖J (s,t) - J₀ (s,t)‖ ≤ ε)
    (M₀ : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM₀ : ∀ᵐ z ∂ν, ∀ q : Jet, M₀ z q = q.2.1 + J₀ z q.2.2)
    (hMInv : (stripJetOperator δ Q 4 M₀).IsInvertible) :
    ∃ F : CobordismFixedBoundaryTimeEndFrame positive δ r P J, F.planes = Q := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨C₀, hC₀, hR₀⟩ := hRate false
  obtain ⟨C₁, hC₁, hR₁⟩ := hRate true
  obtain ⟨A, B, C, hC, hA, hB, hFrame⟩ := exists_cobordismFixedBoundary_traceAngularGauge
    (Proj false) (Proj true) (ProjZero false) (ProjZero true) (hProj false) (hProj true)
    (hQi false) (hQi true) (hPi false) (hPi true) positive hr hC₀ hC₁ hR₀ hR₁
  obtain ⟨L, hL, hJL⟩ := hJb
  obtain ⟨L₀, hL₀, hJ₀L⟩ := hJ₀b
  have hExp := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr positive
  have hS : ∀ᶠ s in tail positive, C * Real.exp (-r * |s|) ≤ 1 := by
    have H := hExp.const_mul C
    rw [mul_zero] at H
    exact H.eventually (Iic_mem_nhds one_pos)
  have hBoth := hFrame.and hS
  obtain ⟨start, hStart⟩ := exists_cobordismFixedBoundary_depth_of_eventually positive _ hBoth
  let U₀ : Set Point := {z | start < signedStripTailLength (!positive) z}
  let K (z : Point) := A z * J z * B z
  have hBs : ContDiffOn ℝ ∞ B (U₀ ∩ closedStrip) := fun z hz ↦
    ((hStart z hz.1).1.2.2.2.2 z.2 hz.2).2.1.contDiffWithinAt
  have hK : ContinuousOn K {q | q ∈ openStrip ∧ start < signedStripTailLength (!positive) q} := by
    let O : Set Point := {q | q ∈ openStrip ∧ start < signedStripTailLength (!positive) q}
    have hJ' : ContinuousOn J O := hJ.mono (fun _ hz ↦ hz.1)
    have hB' : ContinuousOn B O := hBs.continuousOn.mono (fun _ hz ↦ ⟨hz.2, Ioo_subset_Icc_self hz.1⟩)
    exact (hA.continuous.continuousOn.mul hJ').mul hB'
  have hABb (z : Point) (hz : z ∈ U₀ ∩ openStrip) : ‖A z‖ ≤ 2 ∧ ‖B z‖ ≤ 2 := by
    have H := hStart z hz.1
    have H₁ := H.1.2.2.2.2 z.2 (Ioo_subset_Icc_self hz.2)
    have hId : ‖(1 : Endo)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have near (X : Endo) (hX : ‖X - 1‖ ≤ 1) : ‖X‖ ≤ 2 := by
      calc
        ‖X‖ = ‖(X - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖X - 1‖ + ‖(1 : Endo)‖ := norm_add_le _ _
        _ ≤ 2 := by linarith
    exact ⟨near _ (((le_add_of_nonneg_right (fderivWithin ℝ A closedStrip z).opNorm_nonneg).trans H₁.2.2.1).trans H.2),
      near _ (((le_add_of_nonneg_right (fderivWithin ℝ B closedStrip z).opNorm_nonneg).trans H₁.2.2.2).trans H.2)⟩
  have hKb : ∃ L' ≥ (0 : ℝ), ∀ z ∈ openStrip, start < signedStripTailLength (!positive) z → ‖K z‖ ≤ L' := by
    refine ⟨4 * L, by positivity, ?_⟩
    intro z hz hdepth
    obtain ⟨hAz, hBz⟩ := hABb z ⟨hdepth, hz⟩
    calc
      _ ≤ (‖A z‖ * ‖J z‖) * ‖B z‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (2 * L) * 2 := mul_le_mul
        (mul_le_mul hAz (hJL z hz) (norm_nonneg _) (by norm_num)) hBz (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hClose (ε : ℝ) (hε : 0 < ε) : ∃ L' : ℝ, ∀ z ∈ openStrip,
      L' < signedStripTailLength (!positive) z → ‖K z - J₀ z‖ ≤ ε := by
    have hExp' := hExp.const_mul (3 * L₀ * C)
    rw [mul_zero] at hExp'
    have hSmall := hExp'.eventually (Iic_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
    obtain ⟨R, hR⟩ := exists_cobordismFixedBoundary_depth_of_eventually positive _
      ((hCoeff (ε / 8) (by positivity)).and hSmall)
    refine ⟨max start R, ?_⟩
    intro z hz hdepth
    have hs := (le_max_left _ _).trans_lt hdepth
    have H := hStart z hs
    have H₁ := H.1.2.2.2.2 z.2 (Ioo_subset_Icc_self hz)
    have H₂ := hR z ((le_max_right _ _).trans_lt hdepth)
    obtain ⟨hAz, hBz⟩ := hABb z ⟨hs, hz⟩
    have He := fixedBoundary_conj_close (A z) (B z) (J z) (J₀ z) _ L₀ (ε / 8)
      (mul_nonneg hC.le (Real.exp_nonneg _)) hL₀ (by positivity) hAz hBz (hJ₀L z hz)
      ((le_add_of_nonneg_right (fderivWithin ℝ A closedStrip z).opNorm_nonneg).trans H₁.2.2.1)
      ((le_add_of_nonneg_right (fderivWithin ℝ B closedStrip z).opNorm_nonneg).trans H₁.2.2.2) (H₂.1 z.2 hz)
    exact He.trans (by rw [← mul_assoc]; linarith only [H₂.2])
  obtain ⟨R, J', M, hR, hJ', hJ'b, hFar, hM, hMinv⟩ :=
    exists_cobordismFixedBoundary_timeEndReference (!positive) start δ Q J₀ K M₀ hM₀
      hJ₀ hK ⟨L₀, hL₀, hJ₀L⟩ hKb hClose hMInv
  let U : Set Point := {z | R < signedStripTailLength (!positive) z}
  have hSub : U ⊆ U₀ := fun _ hz ↦ hR.trans hz
  have hInverse (z : Point) (hz : z ∈ U ∩ closedStrip) :
      LeftInverse (B z) (A z) ∧ RightInverse (B z) (A z) := by
    have hI := ((hStart z (hSub hz.1)).1.2.2.2.2 z.2 hz.2).1
    rw [hB]
    exact ⟨hI.inverse_apply_self, hI.self_apply_inverse⟩
  refine ⟨{
    depth := R, planes := Q, principal := J', principalContinuous := hJ', principalBound := hJ'b,
    symbol := M, symbolExact := hM, invertible := hMinv, intoModel := A, outOfModel := B,
    intoSmooth := hA.contDiffOn, outSmooth := hBs.mono (inter_subset_inter_left _ hSub),
    inverse := hInverse, intertwines := ?_, intoPlanes := ?_, outPlanes := ?_,
    frameBound := ⟨2, by norm_num, fun z hz ↦ hABb z ⟨hSub hz.1, hz.2⟩⟩,
    jetBound := ?_ }, rfl⟩
  · intro z hz v
    rw [hFar z hz.1]
    change A z (J z (B z (A z v))) = A z (J z v)
    rw [(hInverse z hz).1 v]
  · intro s
    constructor <;> intro H
    · rw [← hP, ← hQ]; exact (hStart (s,0) (hSub H)).1.1
    · rw [← hP, ← hQ]; exact (hStart (s,1) (hSub H)).1.2.2.1
  · intro s
    constructor <;> intro H
    · rw [← hP, ← hQ]; exact (hStart (s,0) (hSub H)).1.2.1
    · rw [← hP, ← hQ]; exact (hStart (s,1) (hSub H)).1.2.2.2.1
  · refine ⟨C, hC.le, fun z hz ↦ ?_⟩
    have hNear : closedStrip ∈ 𝓝 z := mem_of_superset
      ((isOpen_Ioo.preimage continuous_snd : IsOpen openStrip).mem_nhds hz.2) (fun _ hv ↦ Ioo_subset_Icc_self hv)
    have H := ((hStart z (hSub hz.1)).1.2.2.2.2 z.2 (Ioo_subset_Icc_self hz.2)).2.2
    rw [fderivWithin_of_mem_nhds hNear, fderivWithin_of_mem_nhds hNear] at H
    exact ⟨(le_add_of_nonneg_left (A z - 1).opNorm_nonneg).trans H.1,
      (le_add_of_nonneg_left (B z - 1).opNorm_nonneg).trans H.2⟩

end JainFirst.Pairwise

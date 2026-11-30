module

public import JainFirst.Native.StripAnalysis.FrameAtlas
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Bounded core frames from local geometric frames

Shrinking around a core point supplies compact closure inside the original
frame region. Continuity and the closed-strip derivative then give all the
uniform bounds and any prescribed exponential rate on this bounded patch.
-/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)

/-- A genuine local inverse frame yields a core patch with all of the required
completed-operator bounds after shrinking the patch around its center. -/
theorem exists_stripTransverseLocalFrame_of_coreRegion
    (c : StripTransverseModel V) (P : PlaneField) (J : Point → Endomorphism)
    {U : Set Point} (hU : IsOpen U) {x : Point} (hx : x ∈ U)
    (A B : Point → Endomorphism)
    (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hB : ContDiffOn ℝ ∞ B (U ∩ Floer.closedStrip))
    (hInv : ∀ z ∈ U ∩ Floer.closedStrip, LeftInverse (B z) (A z) ∧ RightInverse (B z) (A z))
    (hInter : ∀ z ∈ U ∩ Floer.closedStrip, ∀ v, c.principal z (A z v) = A z (J z v))
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) c.lowerPlane) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) c.upperPlane))
    (hQ : ∀ s, ((s, 0) ∈ U → MapsTo (B (s, 0)) c.lowerPlane (P false s)) ∧
      ((s, 1) ∈ U → MapsTo (B (s, 1)) c.upperPlane (P true s)))
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ F : StripTransverseLocalFrame P J κ, F.model = c ∧ x ∈ F.region ∧ F.region ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let W := ball x (r / 2)
  let K := closedBall x (r / 2) ∩ Floer.closedStrip
  have hcb : closedBall x (r / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hW : W ⊆ U := ball_subset_closedBall.trans hcb
  have hKU : K ⊆ U ∩ Floer.closedStrip := inter_subset_inter hcb Subset.rfl
  have hWU : W ∩ Floer.closedStrip ⊆ U ∩ Floer.closedStrip := inter_subset_inter hW Subset.rfl
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage continuous_snd)
  have ho : UniqueDiffOn ℝ (U ∩ Floer.closedStrip) := by
    rw [inter_comm]
    exact uniqueDiffOn_closedStrip.inter hU
  let DA := fderivWithin ℝ A (U ∩ Floer.closedStrip)
  let DB := fderivWithin ℝ B (U ∩ Floer.closedStrip)
  have hDA : ContinuousOn DA (U ∩ Floer.closedStrip) :=
    (hA.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_fderivWithin ho le_rfl
  have hDB : ContinuousOn DB (U ∩ Floer.closedStrip) :=
    (hB.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_fderivWithin ho le_rfl
  have hNormD : Continuous (fun D : Point →L[ℝ] Endomorphism ↦ ‖D‖) :=
    @continuous_norm (Point →L[ℝ] Endomorphism) _
  have hVal : ContinuousOn (fun z ↦ ‖A z‖ + ‖B z‖) (U ∩ Floer.closedStrip) :=
    hA.continuousOn.norm.add hB.continuousOn.norm
  have hDeriv : ContinuousOn (fun z ↦ ‖DA z‖ + ‖DB z‖) (U ∩ Floer.closedStrip) :=
    (hNormD.comp_continuousOn hDA).add (hNormD.comp_continuousOn hDB)
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn (hVal.mono hKU)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hDeriv.mono hKU)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hKof (z : Point) (hz : z ∈ W ∩ Floer.openStrip) : z ∈ K :=
    ⟨ball_subset_closedBall hz.1, Ioo_subset_Icc_self hz.2⟩
  let F : StripTransverseLocalFrame P J κ := {
    model := c
    region := W
    regionOpen := Metric.isOpen_ball
    intoModel := A
    outOfModel := B
    intoSmooth := hA.mono hWU
    outSmooth := hB.mono hWU
    inverse := fun z hz ↦ hInv z (hWU hz)
    principal := fun z hz ↦ hInter z (hWU hz)
    intoPlanes := fun s ↦ ⟨fun hz ↦ (hP s).1 (hW hz), fun hz ↦ (hP s).2 (hW hz)⟩
    outPlanes := fun s ↦ ⟨fun hz ↦ (hQ s).1 (hW hz), fun hz ↦ (hQ s).2 (hW hz)⟩
    bounded := ⟨max L 0, le_max_right _ _, fun z hz ↦ by
      have hb := (Real.le_norm_self _).trans ((hL z (hKof z hz)).trans (le_max_left L 0))
      exact ⟨(le_add_of_nonneg_right (norm_nonneg (B z))).trans hb,
        (le_add_of_nonneg_left (norm_nonneg (A z))).trans hb⟩⟩
    jetDecay := ⟨max C 0 * Real.exp (κ * R), by positivity, fun z hz ↦ by
      have hb := (Real.le_norm_self _).trans ((hC z (hKof z hz)).trans (le_max_left C 0))
      have hn := inter_mem (hU.mem_nhds (hW hz.1)) (stripClosed_mem_nhds hz.2)
      have heA : DA z = fderiv ℝ A z := fderivWithin_of_mem_nhds hn
      have heB : DB z = fderiv ℝ B z := fderivWithin_of_mem_nhds hn
      rw [heA, heB] at hb
      have hRz : |z.1| ≤ R := by simpa only [Real.norm_eq_abs] using hR z (hKof z hz)
      have hExp : 1 ≤ Real.exp (κ * R) * Real.exp (-κ * |z.1|) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hRz hκ])
      have hBound : max C 0 ≤ (max C 0 * Real.exp (κ * R)) * Real.exp (-κ * |z.1|) := by
        rw [mul_assoc]
        simpa using mul_le_mul_of_nonneg_left hExp (le_max_right C 0)
      exact ⟨(le_add_of_nonneg_right (norm_nonneg (fderiv ℝ B z))).trans (hb.trans hBound),
        (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ A z))).trans (hb.trans hBound)⟩⟩ }
  exact ⟨F, rfl, Metric.mem_ball_self (half_pos hr), hW⟩

end JainFirst.Native.StripAnalysis

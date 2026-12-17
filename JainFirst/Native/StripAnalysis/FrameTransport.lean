module

public import JainFirst.Native.StripAnalysis.FrameAtlas
public import JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Transport of a local model frame to a global strip trivialization

Composition with an exact smooth geometric transition preserves the two
trace planes, the principal symbol, the inverse identities, and the two
exponentially decaying first jets.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)

private theorem norm_fderiv_comp_le_expDecay_on_region
    {U : Set Point} (hU : IsOpen U) (A B : Point → Endomorphism)
    (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hB : ContDiffOn ℝ ∞ B (U ∩ Floer.closedStrip))
    {K C κ : ℝ} (hK : 0 ≤ K)
    (hAb : ∀ z ∈ U ∩ Floer.openStrip, ‖A z‖ ≤ K)
    (hBb : ∀ z ∈ U ∩ Floer.openStrip, ‖B z‖ ≤ K)
    (hAd : ∀ z ∈ U ∩ Floer.openStrip, ‖fderiv ℝ A z‖ ≤ C * Real.exp (-κ * |z.1|))
    (hBd : ∀ z ∈ U ∩ Floer.openStrip, ‖fderiv ℝ B z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    ∀ z ∈ U ∩ Floer.openStrip,
      ‖fderiv ℝ (fun y ↦ (A y).comp (B y)) z‖ ≤ (2 * K * C) * Real.exp (-κ * |z.1|) := by
  intro z hz
  have hc : z ∈ U ∩ Floer.closedStrip := ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have hn := inter_mem (hU.mem_nhds hz.1) (stripClosed_mem_nhds hz.2)
  have ha := ((hA z hc).contDiffAt hn).differentiableAt (by simp)
  have hb := ((hB z hc).contDiffAt hn).differentiableAt (by simp)
  calc
    _ ≤ ‖A z‖ * ‖fderiv ℝ B z‖ + ‖B z‖ * ‖fderiv ℝ A z‖ :=
      norm_fderiv_stripFibre_comp_le A B ha hb
    _ ≤ K * (C * Real.exp (-κ * |z.1|)) + K * (C * Real.exp (-κ * |z.1|)) :=
      add_le_add (mul_le_mul (hAb z hz) (hBd z hz) (norm_nonneg (fderiv ℝ B z)) hK)
        (mul_le_mul (hBb z hz) (hAd z hz) (norm_nonneg (fderiv ℝ A z)) hK)
    _ = _ := by ring

variable [FiniteDimensional ℝ V]

/-- The geometric transition gives the exact same native frame in the other trivialization. -/
theorem StripTransverseLocalFrame.exists_transport
    {κ : ℝ} {P Q : PlaneField} {J J' : Point → Endomorphism}
    (F : StripTransverseLocalFrame Q J' κ)
    (G H : Point → Endomorphism)
    (hG : ContDiffOn ℝ ∞ G (F.region ∩ Floer.closedStrip))
    (hH : ContDiffOn ℝ ∞ H (F.region ∩ Floer.closedStrip))
    (hInv : ∀ z ∈ F.region ∩ Floer.closedStrip,
      LeftInverse (H z) (G z) ∧ RightInverse (H z) (G z))
    (hPrincipal : ∀ z ∈ F.region ∩ Floer.closedStrip, ∀ v, J' z (G z v) = G z (J z v))
    (hGPlane : ∀ s, ((s, 0) ∈ F.region → MapsTo (G (s, 0)) (P false s) (Q false s)) ∧
      ((s, 1) ∈ F.region → MapsTo (G (s, 1)) (P true s) (Q true s)))
    (hHPlane : ∀ s, ((s, 0) ∈ F.region → MapsTo (H (s, 0)) (Q false s) (P false s)) ∧
      ((s, 1) ∈ F.region → MapsTo (H (s, 1)) (Q true s) (P true s)))
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hBounds : ∀ z ∈ F.region ∩ Floer.openStrip, ‖G z‖ ≤ K ∧ ‖H z‖ ≤ K)
    (hDecay : ∀ z ∈ F.region ∩ Floer.openStrip,
      ‖fderiv ℝ G z‖ ≤ C * Real.exp (-κ * |z.1|) ∧
        ‖fderiv ℝ H z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    ∃ F' : StripTransverseLocalFrame P J κ,
      F'.model = F.model ∧ F'.region = F.region ∧
      F'.intoModel = (fun z ↦ (F.intoModel z).comp (G z)) ∧
      F'.outOfModel = (fun z ↦ (H z).comp (F.outOfModel z)) := by
  obtain ⟨K₀, hK₀, hValue⟩ := F.bounded
  obtain ⟨C₀, hC₀, hJet⟩ := F.jetDecay
  let M := max K K₀
  let D := max C C₀
  have hM : 0 ≤ M := hK.trans (le_max_left _ _)
  have hD : 0 ≤ D := hC.trans (le_max_left _ _)
  have hBound (z : Point) (hz : z ∈ F.region ∩ Floer.openStrip) :
      (‖G z‖ ≤ M ∧ ‖H z‖ ≤ M) ∧ (‖F.intoModel z‖ ≤ M ∧ ‖F.outOfModel z‖ ≤ M) :=
    ⟨⟨(hBounds z hz).1.trans (le_max_left _ _), (hBounds z hz).2.trans (le_max_left _ _)⟩,
      ⟨(hValue z hz).1.trans (le_max_right _ _), (hValue z hz).2.trans (le_max_right _ _)⟩⟩
  have hDeriv (z : Point) (hz : z ∈ F.region ∩ Floer.openStrip) :
      (‖fderiv ℝ G z‖ ≤ D * Real.exp (-κ * |z.1|) ∧
        ‖fderiv ℝ H z‖ ≤ D * Real.exp (-κ * |z.1|)) ∧
      (‖fderiv ℝ F.intoModel z‖ ≤ D * Real.exp (-κ * |z.1|) ∧
        ‖fderiv ℝ F.outOfModel z‖ ≤ D * Real.exp (-κ * |z.1|)) := by
    have hL : C * Real.exp (-κ * |z.1|) ≤ D * Real.exp (-κ * |z.1|) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have hR : C₀ * Real.exp (-κ * |z.1|) ≤ D * Real.exp (-κ * |z.1|) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    exact ⟨⟨(hDecay z hz).1.trans hL, (hDecay z hz).2.trans hL⟩,
      ⟨(hJet z hz).1.trans hR, (hJet z hz).2.trans hR⟩⟩
  let A := fun z ↦ (F.intoModel z).comp (G z)
  let B := fun z ↦ (H z).comp (F.outOfModel z)
  let F' : StripTransverseLocalFrame P J κ := {
    model := F.model
    region := F.region
    regionOpen := F.regionOpen
    intoModel := A
    outOfModel := B
    intoSmooth := F.intoSmooth.clm_comp hG
    outSmooth := hH.clm_comp F.outSmooth
    inverse := fun z hz ↦ ⟨fun v ↦ by
      change H z (F.outOfModel z (F.intoModel z (G z v))) = v
      rw [(F.inverse z hz).1 (G z v), (hInv z hz).1 v],
      fun v ↦ by
        change F.intoModel z (G z (H z (F.outOfModel z v))) = v
        rw [(hInv z hz).2 (F.outOfModel z v), (F.inverse z hz).2 v]⟩
    principal := fun z hz v ↦ by
      change F.model.principal z (F.intoModel z (G z v)) = F.intoModel z (G z (J z v))
      rw [F.principal z hz (G z v), hPrincipal z hz v]
    intoPlanes := fun s ↦ ⟨fun hs ↦ ((F.intoPlanes s).1 hs).comp ((hGPlane s).1 hs),
      fun hs ↦ ((F.intoPlanes s).2 hs).comp ((hGPlane s).2 hs)⟩
    outPlanes := fun s ↦ ⟨fun hs ↦ ((hHPlane s).1 hs).comp ((F.outPlanes s).1 hs),
      fun hs ↦ ((hHPlane s).2 hs).comp ((F.outPlanes s).2 hs)⟩
    bounded := ⟨M * M, by positivity, fun z hz ↦ by
      have h := hBound z hz
      exact ⟨(ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h.2.1 h.1.1 (norm_nonneg (G z)) hM),
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul h.1.2 h.2.2 (norm_nonneg (F.outOfModel z)) hM)⟩⟩
    jetDecay := ⟨2 * M * D, by positivity, fun z hz ↦ ⟨
      norm_fderiv_comp_le_expDecay_on_region F.regionOpen F.intoModel G F.intoSmooth hG hM
        (fun w hw ↦ (hBound w hw).2.1) (fun w hw ↦ (hBound w hw).1.1)
        (fun w hw ↦ (hDeriv w hw).2.1) (fun w hw ↦ (hDeriv w hw).1.1) z hz,
      norm_fderiv_comp_le_expDecay_on_region F.regionOpen H F.outOfModel hH F.outSmooth hM
        (fun w hw ↦ (hBound w hw).1.2) (fun w hw ↦ (hBound w hw).2.2)
        (fun w hw ↦ (hDeriv w hw).1.2) (fun w hw ↦ (hDeriv w hw).2.2) z hz⟩⟩ }
  exact ⟨F', rfl, rfl, rfl, rfl⟩

end JainFirst.Native.StripAnalysis

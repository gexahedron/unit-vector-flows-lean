module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame

/-!
# Normalized tests in the original reference frame

Apply the actual tube-frame smoothness theorem to the true longitudinal
derivative on the selected interior component window. The smoothness
input is derived from the supplied tube, not postulated.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

/-- The fixed bounded physical component window, chosen before the
reference neck and every subsequent neck. -/
def componentPhaseWindow (B : ℝ) : Set Point :=
  Ioo (-B) B ×ˢ Ioo (0 : ℝ) 1

theorem isOpen_componentPhaseWindow (B : ℝ) : IsOpen (componentPhaseWindow B) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem componentPhaseWindow_subset_openStrip (B : ℝ) :
    componentPhaseWindow B ⊆ openStrip :=
  fun _ hz ↦ hz.2

/-- A sufficiently long negative neck places the entire fixed window
strictly beyond the splice; only the longitudinal coordinate is shifted. -/
theorem componentPhaseWindow_negative_plateau {B R : ℝ}
    (hR : 2 * (B + 1) ≤ R) {z : Point} (hz : z ∈ componentPhaseWindow B) :
    (z.1 - R, z.2) ∈ closedStrip ∧ z.1 - R ≤ -(R / 2) - 1 :=
  ⟨Ioo_subset_Icc_self hz.2, by have := hz.1.2; linarith⟩

/-- The corresponding statement for a positive neck, with the original
positive sign and the same fixed component window. -/
theorem componentPhaseWindow_positive_plateau {B R : ℝ}
    (hR : 2 * (B + 1) ≤ R) {z : Point} (hz : z ∈ componentPhaseWindow B) :
    (z.1 + R, z.2) ∈ closedStrip ∧ R / 2 + 1 ≤ z.1 + R :=
  ⟨Ioo_subset_Icc_self hz.2, by have := hz.1.1; linarith⟩

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes)
  (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Nonstationarity fixes a bounded window and a genuine nonzero
longitudinal derivative point before any neck is selected. -/
theorem exists_nonstationary_component_phase_window
    (u : Strip D input output) (hu : u.Nonstationary) :
    ∃ B > (0 : ℝ), ∃ z ∈ componentPhaseWindow B,
      mfderiv IP I (stripMap u.map) z (1, 0) ≠ 0 := by
  obtain ⟨z, hz, hn⟩ := exists_native_longitudinal_ne_zero u hu
  let B : ℝ := |z.1| + 1
  refine ⟨B, by dsimp [B]; positivity, z, ?_, hn⟩
  refine ⟨?_, hz⟩
  constructor <;> dsimp [B] <;> linarith [le_abs_self z.1, neg_le_abs z.1]

include i in
/-- A nonzero point of the original component in the retained reference
window yields one normalized physical test in the original fibre, using
the prescribed frame. The required smoothness is proved from the tube. -/
theorem exists_normalized_shifted_reference_component_test
    (u : Strip D input output) (r : ℝ) {U : Set Point}
    (hU : IsOpen U) (hUi : U ⊆ openStrip)
    (hcentre : ∀ z ∈ U,
      stripMap (S.map 0) (z.1 + r, z.2) = stripMap u.map z)
    {z : Point} (hz : z ∈ U)
    (hn : mfderiv IP I (stripMap u.map) z (1, 0) ≠ 0) :
    ∃ K : InteriorPhaseTest E, tsupport K.cutoff ⊆ U ∧
      (∀ w, 0 ≤ K.cutoff w) ∧
      (∫ w, K.cutoff w * K.covector
        (S.frame 0 (w.1 + r, w.2)
          (mfderiv IP I (stripMap u.map) w (1, 0)))) = 1 := by
  have hf := contDiffOn_shifted_reference_longitudinal S i u r hUi hcentre
  have hne : S.frame 0 (z.1 + r, z.2)
      (mfderiv IP I (stripMap u.map) z (1, 0)) ≠ 0 := by
    intro he
    exact hn ((S.frame 0 (z.1 + r, z.2)).injective
      (he.trans (map_zero (S.frame 0 (z.1 + r, z.2))).symm))
  exact JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_normalized_componentPhaseTest
    hU hUi hf hz hne


end JainFirst.Unconditional.ContinuationPhysicalPhase

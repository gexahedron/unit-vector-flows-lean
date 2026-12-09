module

public import JainFirst.StripCompactnessHamiltonianEnergy
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesTest

/-!
# Physical tests of the original continuation end component

A nonstationary native autonomous strip has a nonzero longitudinal
derivative at an interior point. This statement is independent of the
target, boundary labels, Hamiltonian and full endpoint paths. In particular
it covers both compact and moving-boundary continuation end data.

Reading that actual derivative in any supplied smooth physical frame then
produces one compactly supported, normalized phase test before a neck is
chosen. Smoothness of the frame reading is an explicit geometric input;
nonvanishing and normalization are proved here. No weighted translation
vector, Fredholm index, regularity or correction is assumed.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

section Native

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The true longitudinal derivative of every nonstationary native strip
is nonzero somewhere in the open strip, with arbitrary full Hamiltonian
chords. The proof uses the actual geometric energy of this same strip. -/
theorem exists_native_longitudinal_ne_zero
    (u : Strip D input output) (hu : u.Nonstationary) :
    ∃ z ∈ openStrip, mfderiv IP I (stripMap u.map) z (1, 0) ≠ 0 := by
  by_contra! hnone
  have he : u.energy = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    rw [u.density_eq_tame_square hz, hnone z hz]
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  exact (u.energy_pos_of_nonstationary_hamiltonian hu).ne' he

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The nonzero vector is read through the given physical frame along the
same strip; no unrelated model vector is chosen. -/
theorem exists_framed_longitudinal_ne_zero
    (u : Strip D input output) (hu : u.Nonstationary)
    (frame : ∀ z : Point, TangentSpace I (stripMap u.map z) ≃L[ℝ] F) :
    ∃ z ∈ openStrip, frame z (mfderiv IP I (stripMap u.map) z (1, 0)) ≠ 0 := by
  obtain ⟨z, hz, hne⟩ := exists_native_longitudinal_ne_zero u hu
  refine ⟨z, hz, ?_⟩
  intro hzero
  apply hne
  exact (frame z).injective (hzero.trans (map_zero (frame z)).symm)

/-- One normalized physical test and one bounded interior support window
are fixed before every later neck. Only the smoothness of the actual
supplied frame reading is required; its nonvanishing is derived from the
original strip's nonstationarity. -/
theorem exists_normalized_physical_component_test
    (u : Strip D input output) (hu : u.Nonstationary)
    (frame : ∀ z : Point, TangentSpace I (stripMap u.map z) ≃L[ℝ] F)
    (hframe : ContDiffOn ℝ ∞
      (fun z ↦ frame z (mfderiv IP I (stripMap u.map) z (1, 0))) openStrip) :
    ∃ B > (0 : ℝ), ∃ K : InteriorPhaseTest F,
      tsupport K.cutoff ⊆ (Ioo (-B) B ×ˢ Ioo (0 : ℝ) 1) ∧
      (∀ z, 0 ≤ K.cutoff z) ∧
      (∫ z, K.cutoff z * K.covector
        (frame z (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1 := by
  obtain ⟨z, hz, hne⟩ := exists_framed_longitudinal_ne_zero u hu frame
  let B : ℝ := |z.1| + 1
  let U : Set Point := Ioo (-B) B ×ˢ Ioo (0 : ℝ) 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUi : U ⊆ openStrip := fun _ h ↦ h.2
  have hzU : z ∈ U := by
    refine ⟨?_, hz⟩
    constructor <;> dsimp [B] <;> linarith [le_abs_self z.1, neg_le_abs z.1]
  obtain ⟨K, hKU, hKnonneg, hKone⟩ :=
    JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_normalized_componentPhaseTest
      hU hUi (hframe.mono hUi) hzU hne
  exact ⟨B, hB, K, hKU, hKnonneg, hKone⟩

end Native

end JainFirst.Unconditional.ContinuationPhysicalPhase

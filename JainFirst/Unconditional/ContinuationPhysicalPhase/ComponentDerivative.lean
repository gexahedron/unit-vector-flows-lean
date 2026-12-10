module

public import JainFirst.StripCompactnessHamiltonianEnergy

/-!
# An interior nonzero longitudinal derivative of the original end strip

Nonstationarity of the actual native autonomous strip implies that its
longitudinal derivative is nonzero at an interior point. This follows
from the same strip's positive geometric energy and pointwise energy
density formula. The target, full Hamiltonian chords and boundary labels
are arbitrary, so the result applies to both compact and moving ends.

This analytic root is independent of the later bump-test construction.
No weighted translation vector, Fredholm index or regularity is assumed.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)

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

end JainFirst.Unconditional.ContinuationPhysicalPhase

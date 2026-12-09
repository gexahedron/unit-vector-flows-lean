module

public import JainFirst.Floer.ContinuationZeroEnergy
public import JainFirst.Floer.HamiltonianStationaryStripCore

/-!
# The stationary solution for fixed-Hamiltonian continuation

Changing only the compatible almost-complex structure leaves every Hamiltonian
chord as an actual continuation solution. This solution has zero energy and is
the unique zero-energy solution with the given endpoints.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D₀ : StripData form) (D : ContinuationData form)
  (hH : ∀ z x, D.hamiltonian (z, x) = D₀.hamiltonian (z.2, x))
  {L₀ L₁ : Set M}

/-- A fixed Hamiltonian chord gives an actual continuation strip for arbitrary
domain-dependent compatible structures with that same Hamiltonian. -/
def stationaryContinuationStrip (x : HamiltonianChord D₀ L₀ L₁) :
    ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) x.val x.val where
  map := chordStationaryMap D₀ x
  atOutput _ := rfl
  atInput _ := rfl
  atLower _ := x.property.1
  atUpper _ := x.property.2.1
  smooth := (chordStationaryStrip D₀ x).smooth
  equation z hz := by
    have htime : continuationTimeDerivative D (chordStationaryMap D₀ x) z =
        stripTimeDerivative D₀ (chordStationaryMap D₀ x) z := by
      unfold continuationTimeDerivative stripTimeDerivative
      rw [show (fun y ↦ D.hamiltonian (z, y)) =
        (fun y ↦ D₀.hamiltonian (z.2, y)) from funext (hH z)]
    rw [(chordStationaryMap_derivatives D₀ x z hz).1, htime,
      (chordStationaryMap_derivatives D₀ x z hz).2, map_zero, add_zero]
  finiteEnergy := by
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) openStrip).congr_fun
      (fun z hz ↦ ?_) (isOpen_Ioo.preimage continuous_snd).measurableSet
    symm
    rw [continuationDensity, (chordStationaryMap_derivatives D₀ x z hz).1]
    exact SmoothBundleForm.eval₂_zero_left _ _ _

@[simp] theorem stationaryContinuationStrip_map (x : HamiltonianChord D₀ L₀ L₁)
    (z : ChordInterval × ChordInterval) :
    (stationaryContinuationStrip D₀ D hH x).map z = x.val z.2 := rfl

/-- The stationary continuation solution has zero geometric energy. -/
theorem stationaryContinuationStrip_energy (x : HamiltonianChord D₀ L₀ L₁) :
    (stationaryContinuationStrip D₀ D hH x).energy = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  change continuationDensity D (chordStationaryMap D₀ x) z = 0
  rw [continuationDensity, (chordStationaryMap_derivatives D₀ x z hz).1]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

/-- Zero energy identifies a continuation solution with the constructed
stationary chord; no uniqueness premise is supplied. -/
theorem stationaryContinuationStrip_unique [T2Space M]
    (x : HamiltonianChord D₀ L₀ L₁)
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) x.val x.val)
    (hu : u.energy = 0) : u = stationaryContinuationStrip D₀ D hH x :=
  u.eq_of_energy_eq_zero _ hu (stationaryContinuationStrip_energy D₀ D hH x)

end JainFirst.Floer

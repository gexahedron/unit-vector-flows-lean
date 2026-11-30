module

public import JainFirst.Native.BlockC2ClassArea
public import JainFirst.Native.BlockCEnergy
public import JainFirst.StripCompactnessMonotonePeriods
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import all JainFirst.Native.BlockGDiscCoordinates

/-!
# A uniform gap for actual nonstationary block strip energy

The actual labelled area functional has integral-pi periods on both relative
disc summands. Vanishing ambient first homology then gives discrete energy
differences for strips with the same chords. There are four actual chords,
so the positive affine-lattice argument gives one gap over all endpoint pairs
and integral classes. No strip Fredholm index or regularity is used.
-/

public noncomputable section

open CategoryTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The actual three-factor round target is simply connected. -/
theorem block_simplyConnected : SimplyConnectedSpace (Fin 3 → UnitSphere) := by
  let : SimplyConnectedSpace UnitSphere :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let : SimplyConnectedSpace TrineProduct := by
    change SimplyConnectedSpace (UnitSphere × UnitSphere × UnitSphere)
    infer_instance
  exact Native.BlockG.triangleCoordinates.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- Energy differences at fixed actual chords lie in the integral-pi period group. -/
theorem block_strip_energy_difference_mem_pi {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    {input output : Chord t} (u v : NativeInterface.Strip input output) :
    ∃ k : ℤ, u.energy - v.energy = Real.pi * k := by
  let := block_simplyConnected
  let x : Fin 3 → UnitSphere := fun _ ↦ roundSphereNorth
  have hM := StripCompactness.exactAt_one_of_simplyConnected
    (X := TopCat.of (Fin 3 → UnitSphere)) x
  obtain ⟨k, hk⟩ := u.exists_int_area_difference_of_relative_periods hM
    (blockClassArea t).toAddMonoidHom Real.pi (block_classArea_disc_period t) v
  exact ⟨k, by rwa [strip_energy_eq_classArea ht0 ht u,
    strip_energy_eq_classArea ht0 ht v]⟩

/-- One positive energy gap works for every actual nonstationary strip in the block,
with arbitrary endpoints and arbitrary integral labelled class. -/
theorem exists_block_nonstationary_strip_energy_gap {t : ℝ}
    (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    ∃ δ > 0, ∀ {input output : Chord t} (u : NativeInterface.Strip input output),
      u.Nonstationary → δ ≤ u.energy := by
  let := finite_chord ht0 ht
  obtain ⟨δ, hδ, hgap⟩ := exists_uniform_strip_energy_gap_of_discrete_periods
    (fun c : Chord t ↦ c) Real.pi_pos
    (fun _ _ u v ↦ block_strip_energy_difference_mem_pi ht0 ht u v)
  exact ⟨δ, hδ, fun u hu ↦ hgap _ _ u hu⟩

end JainFirst.Native.Slice.Block

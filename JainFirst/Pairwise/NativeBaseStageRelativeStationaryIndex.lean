module

public import JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
import JainFirst.Floer.SplitProductIsolatedFactors
import JainFirst.Floer.HamiltonianStationaryStripCore

/-!
# Stationary native index from the retained relative-chain theorem

A stationary strip has equal complete Hamiltonian chords at its two ends.
The chain consisting of two literal copies therefore matches. Its relative
energy defect is zero, while its relative index defect is the negative of
one copy's index. This uses exactly the existing relative-chain property
at the retained weight, without a second calibration or a smaller weight.
-/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov

open Floer Floer.V4 Floer.SplitProduct TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The actual index of a certified stationary strip vanishes under the
same relative-chain property already retained for the original local
packet. The source and both chain components use the same strip,
transport, tail certification, native index witness and weight. -/
theorem LocalRelativeChainEnergyIndexAt.stationary_nativeIndex_eq_zero
    {D : StripData trineProductForm} {δ : ℝ}
    (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (hu : ¬u.Nonstationary)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix)
    {n : ℤ} (hNative : TrineSpatialSectionHasIndex u T δ n) : n = 0 := by
  have hStationary := (stationaryStrip_iff_not_nonstationary D u).2 hu
  have hEnds : output = input := stationaryStrip_endpoints D u hStationary
  subst output
  have hEnergy : u.energy = 0 := by
    rw [chordStationaryStrip_unique D input u hStationary, chordStationaryStrip_energy]
  have hTwo := hRelative input input u T n hCert hNative 1
    (fun _ ↦ input) (fun _ ↦ input) (fun _ ↦ u) (fun _ ↦ T) (fun _ ↦ n)
    (fun _ ↦ hCert) (fun _ ↦ hNative) rfl (fun _ ↦ rfl) rfl
  change u.energy - (∑ _i : Fin 2, u.energy) =
    Real.pi * ((n - (∑ _i : Fin 2, n) : ℤ) : ℝ) at hTwo
  have hZero : (0 : ℝ) = Real.pi * ((n - (n + n) : ℤ) : ℝ) := by
    simpa only [Fin.sum_univ_two, hEnergy, add_zero, sub_zero] using hTwo
  have hReal : ((n - (n + n) : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hZero.symm).resolve_left Real.pi_ne_zero
  have hInt : n - (n + n) = 0 := by exact_mod_cast hReal
  omega

end JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov

/-- info: 'JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.LocalRelativeChainEnergyIndexAt.stationary_nativeIndex_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov.LocalRelativeChainEnergyIndexAt.stationary_nativeIndex_eq_zero

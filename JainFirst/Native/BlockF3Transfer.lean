module

public import JainFirst.Native.BlockF3Data
public import JainFirst.Native.BlockC2Area
public import JainFirst.StripCompactnessEnergy
import all JainFirst.Native.BlockF3Data
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripClass

/-!
# Strips contained in the frozen target region

A strip whose whole image lies in the frozen region satisfies the fixed product
equation, with exactly the same map, integral labelled class, energy, and
nonstationarity. This is the reduction used in the local-exactness escape
argument. It does not claim that arbitrary strips satisfy the product equation.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false

variable (A : BlockPairData) (hH : ∀ r x, A.hamiltonian (r, x) = 0)

/-- The same literal constant chord, viewed in the fixed product datum. -/
@[expose] def fixedChord {t : ℝ} (x : HamiltonianChord A (vertexTorus t) trine) : Chord t :=
  Block.cornerChord ((cornerChordEquiv A hH t).symm x)

/-- Transporting a zero-Hamiltonian chord preserves its actual path. -/
theorem fixedChord_val {t : ℝ} (x : HamiltonianChord A (vertexTorus t) trine) :
    (fixedChord A hH x).val = x.val := by
  apply ContinuousMap.ext
  intro r
  exact (Native.Gluing.chord_constant_of_zeroHamiltonian A hH x r).symm

/-- The zero-Hamiltonian perturbed derivative is the literal transverse derivative. -/
theorem stripTimeDerivative_zeroHamiltonian
    (f : C(ChordInterval × ChordInterval, Fin 3 → UnitSphere)) (z : ℝ × ℝ) :
    stripTimeDerivative A f z =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3)) (stripMap f) z (0, 1) := by
  rw [stripTimeDerivative,
    show (fun x ↦ A.hamiltonian (z.2, x)) = fun _ ↦ 0 from funext (hH z.2),
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]

/-- The native density of any zero-Hamiltonian datum equals the fixed product density. -/
theorem stripDensity_eq_fixed
    (f : C(ChordInterval × ChordInterval, Fin 3 → UnitSphere)) (z : ℝ × ℝ) :
    stripDensity A f z = stripDensity stripData f z := by
  rw [stripDensity, stripDensity, stripTimeDerivative_zeroHamiltonian A hH,
    stripTimeDerivative_zeroHamiltonian stripData stripData_hamiltonian]

/-- A strip satisfying the product equation along its image is the same actual fixed-datum strip. -/
@[expose] def fixedStrip {t : ℝ} {input output : HamiltonianChord A (vertexTorus t) trine}
    (u : NativeInterface.Strip input output)
    (hJ : ∀ z ∈ openStrip, A.complexStructure.tangentEndomorphism (z.2, stripMap u.map z) =
      (potentialProductStructure (Fin 3)).toEndomorphism (stripMap u.map z)) :
    NativeInterface.Strip (fixedChord A hH input) (fixedChord A hH output) where
  map := u.map
  atOutput r := (u.atOutput r).trans (congrArg (fun f ↦ f r) (fixedChord_val A hH output)).symm
  atInput r := (u.atInput r).trans (congrArg (fun f ↦ f r) (fixedChord_val A hH input)).symm
  atLower := u.atLower
  atUpper := u.atUpper
  smooth := u.smooth
  equation z hz := by
    have he := u.equation z hz
    rw [hJ z hz, stripTimeDerivative_zeroHamiltonian A hH] at he
    rw [stripData_complexStructure,
      stripTimeDerivative_zeroHamiltonian stripData stripData_hamiltonian]
    exact he
  finiteEnergy := u.finiteEnergy.congr (ae_of_all _ fun z ↦ stripDensity_eq_fixed A hH u.map z)

/-- Fixed-region transport preserves the map on the actual compactified square. -/
@[simp] theorem fixedStrip_map {t : ℝ}
    {input output : HamiltonianChord A (vertexTorus t) trine}
    (u : NativeInterface.Strip input output) (hJ) : (fixedStrip A hH u hJ).map = u.map := rfl

/-- Transport to the fixed equation preserves the full integral labelled class. -/
theorem fixedStrip_polygonClass {t : ℝ}
    {input output : HamiltonianChord A (vertexTorus t) trine}
    (u : NativeInterface.Strip input output) (hJ) :
    (fixedStrip A hH u hJ).polygonClass = u.polygonClass := rfl

/-- Transport to the fixed equation preserves the actual geometric energy. -/
theorem fixedStrip_energy {t : ℝ}
    {input output : HamiltonianChord A (vertexTorus t) trine}
    (u : NativeInterface.Strip input output) (hJ) :
    (fixedStrip A hH u hJ).energy = u.energy := by
  apply integral_congr_ae
  exact ae_of_all _ fun z ↦ (stripDensity_eq_fixed A hH u.map z).symm

/-- Transport to the fixed equation preserves nonstationarity exactly. -/
theorem fixedStrip_nonstationary_iff {t : ℝ}
    {input output : HamiltonianChord A (vertexTorus t) trine}
    (u : NativeInterface.Strip input output) (hJ) :
    (fixedStrip A hH u hJ).Nonstationary ↔ u.Nonstationary := Iff.rfl

/-- The area normalization is already available for a relative strip contained in
the frozen region; no variable-structure cap theorem is needed in this sector. -/
theorem energy_eq_classArea_of_frozen_image {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    {U : Set (Fin 3 → UnitSphere)} (hA : RelativeConditions U A)
    {input output : HamiltonianChord A (vertexTorus t) trine}
    (u : NativeInterface.Strip input output)
    (himage : ∀ z ∈ openStrip, stripMap u.map z ∈ U) :
    u.energy = blockClassArea t u.polygonClass := by
  let v := fixedStrip A hH u (fun z hz ↦ hA.2.2.2 z.2 _ (himage z hz))
  have hv := strip_energy_eq_classArea ht0 ht v
  rw [fixedStrip_energy, fixedStrip_polygonClass] at hv
  exact hv

end JainFirst.Native.Slice.Block.F3

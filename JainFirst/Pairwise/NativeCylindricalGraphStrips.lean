module

public import JainFirst.Pairwise.NativeCylindricalGraphChords
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Complete original finite-energy end strips under edge-first regrouping

These are inverse constructions on the native compactified physical maps.
Their complete ends, equation, energy, nonstationarity and real translation
parameter are preserved.  No chosen moduli-space equivalence is assumed.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  (P : StripData (sphereProductForm (Dart E)))
  (hP : ∀ t x, P.hamiltonian (t, x) = 0)
  (L₀ L₁ : Set (Dart E → UnitSphere))
  {input output : HamiltonianChord (compactData edge P)
    (compactSupport edge L₀) (compactSupport edge L₁)}

local notation "ia" => fullChord edge P hP L₀ L₁ input
local notation "ib" => fullChord edge P hP L₀ L₁ output

/-- Assemble the entire original strip, including its two compactified open ends. -/
def fullStrip (u : Strip (compactData edge P) input output) : Strip P ia ib where
  map := fullMap edge u.map
  atOutput t := by
    change assemble edge (u.map (chordStart, t)) = _
    rw [u.atOutput, fullChord_val]
  atInput t := by
    change assemble edge (u.map (chordFinish, t)) = _
    rw [u.atInput, fullChord_val]
  atLower s := u.atLower s
  atUpper s := u.atUpper s
  smooth := fullMap_smooth edge u.smooth
  equation z hz := (fullMap_equation_iff edge P hP u.smooth hz).2 (u.equation z hz)
  finiteEnergy := u.finiteEnergy.congr_fun
    (fun _z hz ↦ (fullMap_density edge P hP u.smooth hz).symm)
    (isOpen_Ioo.preimage continuous_snd).measurableSet

/-- Extract the same selected pair and every remaining original dart. -/
def compactStrip (u : Strip P ia ib) : Strip (compactData edge P) input output where
  map := compactMap edge u.map
  atOutput t := by
    change coordinates edge (u.map (chordStart, t)) = _
    rw [u.atOutput, fullChord_val, coordinates_assemble]
  atInput t := by
    change coordinates edge (u.map (chordFinish, t)) = _
    rw [u.atInput, fullChord_val, coordinates_assemble]
  atLower s := (coordinates_mem_compactSupport edge L₀ _).mpr (u.atLower s)
  atUpper s := (coordinates_mem_compactSupport edge L₁ _).mpr (u.atUpper s)
  smooth := compactMap_smooth edge u.smooth
  equation z hz := by
    apply (fullMap_equation_iff edge P hP (compactMap_smooth edge u.smooth) hz).1
    rw [fullMap_compactMap]
    exact u.equation z hz
  finiteEnergy := by
    refine u.finiteEnergy.congr_fun (fun z hz ↦ ?_)
      (isOpen_Ioo.preimage continuous_snd).measurableSet
    have h := fullMap_density edge P hP (compactMap_smooth edge u.smooth) hz
    rwa [fullMap_compactMap] at h

private theorem strip_ext_map {E' H M : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {A : StripData σ}
    {K₀ K₁ : Set M} {a b : HamiltonianChord A K₀ K₁} {u v : Strip A a b}
    (h : u.map = v.map) : u = v := by
  cases u
  cases v
  cases h
  rfl

@[simp] theorem fullStrip_compactStrip (u : Strip P ia ib) :
    fullStrip edge P hP L₀ L₁ (compactStrip edge P hP L₀ L₁ u) = u :=
  strip_ext_map (fullMap_compactMap edge u.map)

@[simp] theorem compactStrip_fullStrip (u : Strip (compactData edge P) input output) :
    compactStrip edge P hP L₀ L₁ (fullStrip edge P hP L₀ L₁ u) = u :=
  strip_ext_map (compactMap_fullMap edge u.map)

def stripEquiv : Strip (compactData edge P) input output ≃ Strip P ia ib where
  toFun := fullStrip edge P hP L₀ L₁
  invFun := compactStrip edge P hP L₀ L₁
  left_inv := compactStrip_fullStrip edge P hP L₀ L₁
  right_inv := fullStrip_compactStrip edge P hP L₀ L₁

/-- The topology is the original compact-open strip topology on both sides. -/
def stripHomeomorph : Strip (compactData edge P) input output ≃ₜ Strip P ia ib where
  toEquiv := stripEquiv edge P hP L₀ L₁
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (ContinuousMap.continuous_postcomp (assembleC edge)).comp continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (ContinuousMap.continuous_postcomp (coordinatesC edge)).comp continuous_induced_dom

theorem fullStrip_energy (u : Strip (compactData edge P) input output) :
    (fullStrip edge P hP L₀ L₁ u).energy = u.energy := by
  exact setIntegral_congr_fun (isOpen_Ioo.preimage continuous_snd).measurableSet
    (fun _z hz ↦ fullMap_density edge P hP u.smooth hz)

theorem fullStrip_nonstationary_iff (u : Strip (compactData edge P) input output) :
    (fullStrip edge P hP L₀ L₁ u).Nonstationary ↔ u.Nonstationary := by
  constructor
  · rintro ⟨s, s', t, h⟩
    exact ⟨s, s', t, fun he ↦ h (congrArg (assemble edge) he)⟩
  · rintro ⟨s, s', t, h⟩
    exact ⟨s, s', t, fun he ↦ h ((coordinateDiffeomorph edge).symm.injective he)⟩

/-- The same real translation parameter acts on the original full physical maps. -/
theorem fullStrip_translation_iff (u v : Strip (compactData edge P) input output) (a : ℝ) :
    (∀ s t, (fullStrip edge P hP L₀ L₁ u).map (stripParameter s, t) =
      (fullStrip edge P hP L₀ L₁ v).map (stripParameter (s + a), t)) ↔
    (∀ s t, u.map (stripParameter s, t) = v.map (stripParameter (s + a), t)) := by
  constructor
  · intro h s t
    exact (coordinateDiffeomorph edge).symm.injective (h s t)
  · intro h s t
    exact congrArg (assemble edge) (h s t)

end JainFirst.Pairwise.NativeCylindricalGraph

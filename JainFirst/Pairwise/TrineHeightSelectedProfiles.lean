module

public import JainFirst.Pairwise.TrineHeightEnergyGap
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Pairwise.TrineSpatialReverseTrace
public import JainFirst.Pairwise.TrineSpatialSectionBoundaryAxes
public import JainFirst.Floer.NativeStripSelectedProfiles
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Selected profiles of the actual first-height trine strips

The compact trine and equator branes, their four actual height chords,
and the geometric positive energy gap give simultaneous finite extraction
from every bounded-energy sequence. All mass and convergence conclusions
refer to the original translated strips. Concentration sets are retained.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local notation "hω" => isSymplectic_trineProductForm

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (B false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (B true).carrier := trineArcBrane_compactSpace true

/-- The actual physical inclusion uses the original product metric. -/
theorem trineSpatialInclusion_isometry : Isometry trineSpatialInclusion :=
  Isometry.of_dist_eq trineSpatialInclusion_dist

/-- The actual physical inclusion is a smooth immersion. -/
theorem trineSpatialInclusion_isImmersion :
    IsImmersion I₃ 𝓘(ℝ, Fin 3 → Vec3) ∞ trineSpatialInclusion :=
  contMDiff_trineSpatialInclusion.isImmersion_of_injective_mfderiv
    (by simp) trineSpatialInclusion_derivative_injective

/-- The full initial-point locus is discrete because the actual chord
carrier is equivalent to the four endpoint labels. -/
theorem prescribedHeight_chordInitial_discrete
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    IsDiscrete (chordInitialPoints D globalTrine globalEquators) := by
  let : Finite (HamiltonianChord D globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv D ε hH hε hπ)
  let : Finite (chordInitialPoints D globalTrine globalEquators) :=
    Finite.of_equiv (HamiltonianChord D globalTrine globalEquators)
      (chordInitialEquiv D ambientForm_nondegenerate)
  exact (Set.toFinite _).isDiscrete

/-- A filled profile of the original trine/equator sequence, with its
actual endpoints, concentration points, density and physical inclusion. -/
abbrev TrineSelectedStripProfile {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) (c : ℕ → ℝ) (χ : ℝ) :=
  NativeSelectedStripProfile hω trineSpatialInclusion u c χ

/-- For a fixed prescribed first-height datum, one positive profile cost
works for every pair of actual endpoints and every bounded-energy sequence.
The profiles are ordered and separated, their total number has the original
energy bound, and complementary local-window mass tends uniformly to zero. -/
theorem exists_prescribedHeight_selected_strip_profiles
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord D globalTrine globalEquators}
      (u : ℕ → Strip D input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ), StrictMono σ ∧ (N : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
        (∀ i, Nonempty (TrineSelectedStripProfile (u ∘ σ) (c i) χ)) ∧
        ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          (∀ i, R ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η := by
  have hL₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hL₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  obtain ⟨κ, hκ, hGap⟩ := exists_prescribedHeight_nonstationary_energy_gap ε D hH hε hπ
  exact exists_nativeStrip_selected_profiles hω trineSpatialInclusion_isometry
    trineSpatialInclusion_isImmersion (trineArcBrane_lagrangian false)
    (trineArcBrane_lagrangian true) hL₀.symm hL₁.symm
    (prescribedHeight_chordInitial_discrete ε D hH hε hπ) hκ (fun u hu ↦ hGap _ _ u hu)

end JainFirst.Pairwise.TrineAmbient

module

public import JainFirst.Pairwise.TrineHeightClosedChainIndex
public import JainFirst.Floer.SplitProductIsolatedFactors
public import JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.Strip

/-!
# Actual diagonal index and energy

A single same-ended strip is a closed chain. Its original energy is
therefore π times its actual full native index at one family-uniform small
weight. In particular every stationary actual index is zero, and every
diagonal strip of actual index two has energy `2π` and is nonstationary.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- A stationary original strip is the actual chord strip and has zero
original energy, even before a weight or index is chosen. -/
theorem trineStrip_energy_eq_zero_of_not_nonstationary
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (hu : ¬u.Nonstationary) : u.energy = 0 := by
  have hstat := (stationaryStrip_iff_not_nonstationary D u).2 hu
  have he := stationaryStrip_endpoints D u hstat
  subst output
  rw [chordStationaryStrip_unique D input u hstat, chordStationaryStrip_energy]

/-- The one-component closed-chain calibration concerns the actual full
native index of the original same-ended strip. -/
theorem exists_trineHeight_family_uniform_diagonal_energy_index
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input input)
        (T : StripProductTransport (trineSpatialIndexedMap u.map)) (m : ℤ),
        (∀ j, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix) →
        TrineSpatialSectionHasIndex u T δ m → u.energy = Real.pi * (m : ℝ) := by
  obtain ⟨κ, hκ, hClosed⟩ :=
    exists_trineHeight_family_uniform_closedChain_energy_index ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input u T m hCert hIndex ↦ ?_⟩
  have h := hClosed D hH hRound δ hδ hδκ 0 (fun _ ↦ input) (fun _ ↦ input)
    (fun _ ↦ u) (fun _ ↦ T) (fun _ ↦ m) (fun _ ↦ hCert) (fun _ ↦ hIndex)
    (fun i ↦ i.elim0) rfl
  change (∑ _i : Fin 1, u.energy) = Real.pi * ((∑ _i : Fin 1, m : ℤ) : ℝ) at h
  simpa only [Fin.sum_univ_one] using h

/-- Every actual certified full native index of a stationary strip is
zero. The original spatial operator is retained throughout. -/
theorem exists_trineHeight_family_uniform_stationary_index_zero
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output)
        (T : StripProductTransport (trineSpatialIndexedMap u.map)),
        (∀ j, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix) →
        ∀ m : ℤ, TrineSpatialSectionHasIndex u T δ m → ¬u.Nonstationary → m = 0 := by
  obtain ⟨κ, hκ, hDiagonal⟩ :=
    exists_trineHeight_family_uniform_diagonal_energy_index ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u T hCert m hIndex hu ↦ ?_⟩
  have hstat := (stationaryStrip_iff_not_nonstationary D u).2 hu
  have he := stationaryStrip_endpoints D u hstat
  subst output
  have h := hDiagonal D hH hRound δ hδ hδκ input u T m hCert hIndex
  rw [trineStrip_energy_eq_zero_of_not_nonstationary u hu] at h
  have hm : (m : ℝ) = 0 := (mul_eq_zero.mp h.symm).resolve_left Real.pi_ne_zero
  exact_mod_cast hm

/-- Diagonal index two is exactly the first relative-disc energy threshold.
Its source strips are nonstationary as a consequence of that energy. -/
theorem exists_trineHeight_family_uniform_diagonal_indexTwo_energy
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input input)
        (T : StripProductTransport (trineSpatialIndexedMap u.map)),
        (∀ j, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix) →
        TrineSpatialSectionHasIndex u T δ 2 → u.energy = 2 * Real.pi ∧ u.Nonstationary := by
  obtain ⟨κ, hκ, hDiagonal⟩ :=
    exists_trineHeight_family_uniform_diagonal_energy_index ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input u T hCert hIndex ↦ ?_⟩
  have h := hDiagonal D hH hRound δ hδ hδκ input u T 2 hCert hIndex
  have hEnergy : u.energy = 2 * Real.pi := by simpa only [Int.cast_ofNat, mul_comm] using h
  refine ⟨hEnergy, ?_⟩
  by_contra hu
  have hZero := trineStrip_energy_eq_zero_of_not_nonstationary u hu
  linarith [Real.pi_pos]

end JainFirst.Pairwise.TrineAmbient

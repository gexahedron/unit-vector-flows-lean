module

public import JainFirst.Pairwise.TrineHeightSelectedProfiles
public import JainFirst.Floer.NativeStripEmptySelected
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Nonempty profile extraction for nonstationary first-height strips

Uniformly vanishing local windows force eventual stationarity on the
actual trine/equator pair. Consequently a bounded-energy sequence of
nonstationary strips has a nonempty selected family. A selected level
with no concentration points is itself nonstationary.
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

/-- Empty concentration leaves the actual nonstationary-strip alternative
in the selected profile's essentiality conclusion. -/
theorem trineSelectedStripProfile_nonstationary_of_concentration_empty
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : TrineSelectedStripProfile u c χ) (hZ : p.concentration = ∅) :
    p.strip.Nonstationary := by
  rcases p.essential with h | h
  · rw [hZ] at h
    exact (Finset.not_nonempty_empty h).elim
  · exact h

/-- For the actual first-height pair, uniform disappearance of all local
windows forces matching external chords, zero limiting original energy,
and eventual stationarity of the entire compactified strips. -/
theorem prescribedHeight_small_windows_eventually_stationary
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hSmall : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (u n).longitudinalWindowMass s 2 < η) :
    output = input ∧ Tendsto (fun n ↦ (u n).energy) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, SplitProduct.StationaryStrip D (u n) := by
  have hL₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hL₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  exact nativeStrip_selected_empty_stationary trineSpatialInclusion_isometry
    trineSpatialInclusion_isImmersion hω (prescribedHeight_nativeNondegenerate D ε hH hε hπ)
    hL₀.symm hL₁.symm (prescribedHeight_chordInitial_discrete ε D hH hε hπ) u hA hSmall

/-- The selected family is nonempty for every bounded-energy sequence of
actual nonstationary first-height strips. The profile cost, original energy
bound, ordered centers and complementary-window control are all retained. -/
theorem exists_prescribedHeight_nonstationary_selected_strip_profiles
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord D globalTrine globalEquators}
      (u : ℕ → Strip D input output) {A : ℝ},
      (∀ n, (u n).energy ≤ A) → (∀ n, (u n).Nonstationary) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin (N + 1) → ℕ → ℝ), StrictMono σ ∧
        ((N + 1 : ℕ) : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
        (∀ i, Nonempty (TrineSelectedStripProfile (u ∘ σ) (c i) χ)) ∧
        ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          (∀ i, R ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < η := by
  obtain ⟨χ, hχ, hExtract⟩ := exists_prescribedHeight_selected_strip_profiles ε D hH hε hπ
  refine ⟨χ, hχ, ?_⟩
  intro input output u A hA hNonstationary
  obtain ⟨N, σ, c, hσ, hBudget, hOrder, hOrdered, hProfiles, hSmall⟩ := hExtract u hA
  cases N with
  | zero =>
    have hSmall' : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
        ((u ∘ σ) n).longitudinalWindowMass s 2 < η := by
      intro η hη
      obtain ⟨R, _, hR⟩ := hSmall η hη
      filter_upwards [hR] with n hn s
      exact hn s (fun i ↦ i.elim0)
    obtain ⟨_, hEnergy, _⟩ := prescribedHeight_small_windows_eventually_stationary
      ε D hH hε hπ (u ∘ σ) (fun n ↦ hA (σ n)) hSmall'
    obtain ⟨κ, hκ, hGap⟩ := exists_prescribedHeight_nonstationary_energy_gap ε D hH hε hπ
    obtain ⟨n, hn⟩ := (hEnergy.eventually (gt_mem_nhds hκ)).exists
    exact ((hGap input output (u (σ n)) (hNonstationary (σ n))).not_gt hn).elim
  | succ N =>
    exact ⟨N, σ, c, hσ, hBudget, hOrder, hOrdered, hProfiles, hSmall⟩

end JainFirst.Pairwise.TrineAmbient

module

public import JainFirst.Pairwise.TrineHeightSelectedProfiles
public import JainFirst.Floer.NativeStripFiniteSelectedConservation
public import JainFirst.Floer.SignedSquareEmbeddedRetracts
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Conservation for a bubble-free selected trine family

The compact embedded trine and equator branes supply the actual square
neighborhood retractions. For a nonempty selected family with empty
concentration sets, the prescribed height gives endpoint matching, the
full original energy limit and eventual addition of signed relative classes.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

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

/-- Compact smooth embeddings of the actual boundary branes give the
ambient and both labelled neighborhood retractions. -/
theorem exists_trineSquareNeighborhoodRetracts :
    ∃ n : ℕ, Nonempty (SquareNeighborhoodRetracts TrineProduct
      (EuclideanSpace ℝ (Fin n)) globalTrine globalEquators) := by
  have hL₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hL₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  simpa only [hL₀, hL₁] using exists_squareNeighborhoodRetracts_of_smoothEmbedding
    (trineArcBrane_isSmoothEmbedding false) (trineArcBrane_isSmoothEmbedding true)

/-- Every nonempty bubble-free selected first-height family matches its
actual chords. Its energy sum is the limit on the full selected sequence,
and its signed relative class sum eventually equals the original class.
Neither conservation identity nor a retraction is supplied as a hypothesis. -/
theorem prescribedHeight_selected_finite_endpoints_energy_class
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile u (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < η)
    (hZ : ∀ i, (p i).concentration = ∅) :
    output = (p 0).output ∧
      (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
      (p (Fin.last N)).input = input ∧
      Tendsto (fun n ↦ (u n).energy) atTop (𝓝 (∑ i, (p i).strip.energy)) ∧
      ∀ᶠ n in atTop, (u n).polygonClass = ∑ i, (p i).strip.polygonClass := by
  have hL₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hL₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  have hnd := prescribedHeight_nativeNondegenerate D ε hH hε hπ
  have hDisc := prescribedHeight_chordInitial_discrete ε D hH hε hπ
  obtain ⟨n, ⟨retracts⟩⟩ := exists_trineSquareNeighborhoodRetracts
  obtain ⟨hOut, hMatch, hIn, _⟩ := exists_nativeStrip_selected_finite_class_energy
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion hω hnd
    hL₀.symm hL₁.symm hDisc retracts hA p hOrder hSmall hZ
  obtain ⟨hEnergy, hClass⟩ := nativeStrip_selected_finite_class_energy
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion hω hnd
    hL₀.symm hL₁.symm hDisc retracts hA p hOrder hSmall hZ
  exact ⟨hOut, hMatch, hIn, hEnergy, hClass⟩

end JainFirst.Pairwise.TrineAmbient

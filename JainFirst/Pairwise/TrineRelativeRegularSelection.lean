module

public import JainFirst.Pairwise.TrineRelativeChordStratum
public import JainFirst.Pairwise.TrineHeightOffCenterEnergy
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Simultaneous regularity for the first-height chord strata

The four physical chords give sixteen ordered strata. A finite
intersection retains every actual nonstationary strip. A second,
countable intersection supplies regularity at arbitrarily small positive
weights. The weight may then be chosen below the index and isolation
thresholds of the selected datum, without changing the selected parameter.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Λ" => HilbertParameters
local notation "J₀" => triangleProductStructure

/-- One residual set works on all sixteen ordered height-chord strata.
The conclusion ranges over the full actual Hamiltonian-chord type. -/
theorem exists_trineHeight_uniform_residual_regularStrips
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (data : Λ → StripData trineProductForm)
      (_hH : ∀ a t x, (data a).hamiltonian (t, x) = firstSphereHeightHamiltonian ε x),
      (∀ a (b : Bool × Bool), ∃ U : Set TrineProduct, IsOpen U ∧
        globalArcEndPoint b.1 b.2 ∈ U ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
          ∀ w : TangentSpace Iₛ x,
            (data a).complexStructure.tangentEndomorphism (t, x) w = J₀ x w) →
      ∀ δ : ℝ, 0 < δ → δ < γ →
      (∀ (a : Λ) (input output : HamiltonianChord (data a) globalTrine globalEquators)
          (u : Strip (data a) input output),
        u.Nonstationary → Nonempty (TrineRelativeJointCenter data a u δ)) →
      ∀ᶠ a in residual Λ,
        ∀ (input output : HamiltonianChord (data a) globalTrine globalEquators)
          (u : Strip (data a) input output),
          u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ) := by
  obtain ⟨γ, hγ, hStratum⟩ :=
    exists_trineHeight_uniform_residual_regularChordStratum ε hε hπ
  refine ⟨γ, hγ, fun data hH hRound δ hδ hδγ hCenters ↦ ?_⟩
  have hAll : ∀ᶠ a in residual Λ, ∀ input output : Bool × Bool,
      ∀ u : Strip (data a)
        (prescribedHeightChord (data a) ε (hH a) input.1 input.2)
        (prescribedHeightChord (data a) ε (hH a) output.1 output.2),
        u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ) := by
    rw [eventually_countable_forall]
    intro input
    rw [eventually_countable_forall]
    intro output
    exact hStratum data hH hRound input output δ hδ hδγ
      (fun a u hu ↦ hCenters a _ _ u hu)
  filter_upwards [hAll] with a ha input output u hu
  obtain ⟨i, rfl⟩ := (prescribedHeightChord_bijective (data a) ε (hH a) hε hπ).surjective input
  obtain ⟨o, rfl⟩ := (prescribedHeightChord_bijective (data a) ε (hH a) hε hπ).surjective output
  exact ha i o u hu

/-- Countably many weights are selected simultaneously. Consequently each
parameter in one residual set has actual regular charts at weights below
every positive threshold, including thresholds depending on that parameter.
The joint-center input is geometric; it contains the literal physical
equation and its actual derivatives. -/
theorem exists_trineHeight_uniform_residual_smallWeight_regularStrips
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (data : Λ → StripData trineProductForm)
      (_hH : ∀ a t x, (data a).hamiltonian (t, x) = firstSphereHeightHamiltonian ε x),
      (∀ a (b : Bool × Bool), ∃ U : Set TrineProduct, IsOpen U ∧
        globalArcEndPoint b.1 b.2 ∈ U ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
          ∀ w : TangentSpace Iₛ x,
            (data a).complexStructure.tangentEndomorphism (t, x) w = J₀ x w) →
      (∀ δ : ℝ, 0 < δ → δ < γ →
        ∀ (a : Λ) (input output : HamiltonianChord (data a) globalTrine globalEquators)
          (u : Strip (data a) input output),
          u.Nonstationary → Nonempty (TrineRelativeJointCenter data a u δ)) →
      ∀ᶠ a in residual Λ, ∀ κ : ℝ, 0 < κ →
        ∃ δ > (0 : ℝ), δ < γ ∧ δ < κ ∧
          ∀ (input output : HamiltonianChord (data a) globalTrine globalEquators)
            (u : Strip (data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ) := by
  obtain ⟨γ, hγ, hRegular⟩ :=
    exists_trineHeight_uniform_residual_regularStrips ε hε hπ
  refine ⟨γ, hγ, fun data hH hRound hCenters ↦ ?_⟩
  let weight (n : ℕ) : ℝ := γ / ((n : ℝ) + 2)
  have hPositive (n : ℕ) : 0 < weight n := by dsimp [weight]; positivity
  have hBelow (n : ℕ) : weight n < γ := by
    dsimp [weight]
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).mpr
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hAll : ∀ᶠ a in residual Λ, ∀ n : ℕ,
      ∀ (input output : HamiltonianChord (data a) globalTrine globalEquators)
        (u : Strip (data a) input output),
        u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u (weight n)) := by
    rw [eventually_countable_forall]
    intro n
    exact hRegular data hH hRound (weight n) (hPositive n) (hBelow n)
      (hCenters (weight n) (hPositive n) (hBelow n))
  filter_upwards [hAll] with a ha κ hκ
  obtain ⟨n, hn⟩ := exists_nat_gt (γ / κ)
  refine ⟨weight n, hPositive n, hBelow n, ?_, ha n⟩
  dsimp [weight]
  apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 2)).mpr
  have h := (div_lt_iff₀ hκ).mp hn
  nlinarith

/-- Residual selection and recentering give one common weight for every
isolated strip of each selected datum. Equal-ended isolated native orbits
then have one energy and one canonical degree. Finiteness of bounded-energy
subsets implies finiteness of the entire isolated fibre. -/
theorem exists_trineHeight_uniform_residual_isolated_energy_degree
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ γ > (0 : ℝ), ∀ (data : Λ → StripData trineProductForm)
      (_hH : ∀ a t x, (data a).hamiltonian (t, x) = firstSphereHeightHamiltonian ε x),
      (∀ a (b : Bool × Bool), ∃ U : Set TrineProduct, IsOpen U ∧
        globalArcEndPoint b.1 b.2 ∈ U ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U,
          ∀ w : TangentSpace Iₛ x,
            (data a).complexStructure.tangentEndomorphism (t, x) w = J₀ x w) →
      (∀ δ : ℝ, 0 < δ → δ < γ →
        ∀ (a : Λ) (input output : HamiltonianChord (data a) globalTrine globalEquators)
          (u : Strip (data a) input output),
          u.Nonstationary → Nonempty (TrineRelativeJointCenter data a u δ)) →
      ∀ᶠ a in residual Λ, ∃ δ > (0 : ℝ), δ < γ ∧
        TrineHeightIsolatedRegularity (D := data a) δ ∧
        ∀ (input output : HamiltonianChord (data a)
          (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true)),
          (∀ q r : IsolatedStrip input output,
            q.val.energy = r.val.energy ∧
              NativeTorusWeights.nativeIsolatedDegree q = NativeTorusWeights.nativeIsolatedDegree r) ∧
          ((∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite) →
            Finite (IsolatedStrip input output)) := by
  obtain ⟨γ, hγ, hSmall⟩ :=
    exists_trineHeight_uniform_residual_smallWeight_regularStrips ε hε hπ
  refine ⟨γ, hγ, fun data hH hRound hCenters ↦ ?_⟩
  filter_upwards [hSmall data hH hRound hCenters] with a ha
  obtain ⟨κ₁, hκ₁, hCenter⟩ :=
    exists_prescribedHeight_uniform_isolatedRegularity_of_offCenter ε hε hπ (hH a) (hRound a)
  obtain ⟨κ₂, hκ₂, hEnergy⟩ :=
    NativeTorusWeights.exists_prescribedHeight_uniform_nativeIsolated_degree_and_finiteness
      ε hε hπ (hH a) (hRound a)
  obtain ⟨δ, hδ, hδγ, hδκ, hOff⟩ := ha (min κ₁ κ₂) (lt_min hκ₁ hκ₂)
  have hRegular := hCenter δ hδ (hδκ.trans_le (min_le_left _ _))
    (fun input output u hu _ ↦ hOff input output u hu)
  exact ⟨δ, hδ, hδγ, hRegular,
    hEnergy δ hδ (hδκ.trans_le (min_le_right _ _)) hRegular⟩

end JainFirst.Pairwise.TrineAmbient

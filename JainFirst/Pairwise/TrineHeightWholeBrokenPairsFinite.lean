module

public import JainFirst.Pairwise.TrineHeightWholeFibreFinite
public import JainFirst.Pairwise.TrineHeightBrokenBoundaryFinite
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Pairwise.NativeLabelEquiv

/-!
# Finiteness of the whole original two-level isolated-pair carrier

An actual intermediate Hamiltonian chord and two original isolated strip
orbits determine the existing two-level carrier. Its entire sigma type is
finite because the actual chord carrier has four elements and every
original isolated fibre is finite. No energy cutoff or gluing assertion
enters this conclusion.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct NativeTorusWeights NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Finite actual chord and isolated-orbit carriers give finiteness of the
literal original intermediate-chord sigma type, at every energy. -/
theorem trineBrokenIsolatedPair_finite_of_isolated_finite
    {D : StripData trineProductForm} {L₀ L₁ : Set TrineProduct}
    [Finite (HamiltonianChord D L₀ L₁)]
    (hFinite : ∀ (input output : HamiltonianChord D L₀ L₁),
      Finite (IsolatedStrip input output))
    (input output : HamiltonianChord D L₀ L₁) :
    Finite (TrineBrokenIsolatedPair input output) := by
  let (x y : HamiltonianChord D L₀ L₁) : Finite (IsolatedStrip x y) := hFinite x y
  dsimp only [TrineBrokenIsolatedPair]
  infer_instance

/-- At one weight interval before the datum, the entire original two-level
isolated-pair carrier is finite for every original endpoint pair. -/
theorem exists_trineHeight_family_uniform_brokenPairs_finite
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators),
        Finite (TrineBrokenIsolatedPair input output) := by
  obtain ⟨κ, hκ, hFinite⟩ := exists_trineHeight_family_uniform_isolated_finite ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ hSelected input output ↦ ?_⟩
  let : Finite (HamiltonianChord D globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv D ε hH hε hπ)
  exact trineBrokenIsolatedPair_finite_of_isolated_finite
    (hFinite D hH hRound δ hδ hδκ hSelected) input output

end JainFirst.Pairwise.TrineAmbient

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The same unrestricted finiteness holds for the actual native-labelled
intermediate chords and original isolated translation quotients. -/
theorem exists_nativeHeight_family_uniform_brokenPairs_finite
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)),
        Finite (TrineBrokenIsolatedPair input output) := by
  obtain ⟨κ, hκ, hFinite⟩ := exists_nativeHeight_family_uniform_isolated_finite ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ hSelected input output ↦ ?_⟩
  let : Finite (HamiltonianChord D (nativeLabels false) (nativeLabels true)) :=
    Finite.of_equiv (Bool × Bool)
      ((prescribedHeightChordEquiv D ε hH hε hπ).trans nativeLabelChordEquiv)
  exact trineBrokenIsolatedPair_finite_of_isolated_finite
    (hFinite D hH hRound δ hδ hδκ hSelected) input output

end JainFirst.Pairwise.NativeTorusWeights

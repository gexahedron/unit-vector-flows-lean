module

public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.NativeInterface.V2.Application

/-!
# The normalized two-boundary chart on the selected graph height family

This chart uses the actual selected Hamiltonian chord and the actual moved
upper embedding. Its center frame equals the preferred model identification.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V D : Type} [Fintype V] [Fintype D] (G : Graph V D)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart D)
local notation "Eₛ" => (Dart D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (Dart D → UnitSphere)
local notation "P" => roundGraphHeightPairData G φ
local notation "L" X => V2.decoratedLabels G X
local notation "j" X => decoratedBraneParam G φ (V2.decoration X)
local notation "C" => (fun X Y : Option V2.Label ↦ HamiltonianChord (P X Y) (L X) (L Y))
local notation "hσ" => sphereProductForm_isSymplectic (Dart D)

/-- A simultaneous chart at every actual stationary graph chord, normalized
to the exact frame at time zero in the native end realization. -/
theorem exists_normalized_roundGraphHeightChordChart (X Y : Option V2.Label) (g : C X Y) :
    ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
      (hx : g.val chordStart ∈ ψ.source) (Q₀ Q₁ : Submodule ℝ Eₛ),
      ψ (g.val chordStart) = 0 ∧
      partialChartFrame ψ (g.val chordStart) hx =
        tangentSpaceCastModel Iₛ (g.val chordStart) ∧
      ψ.toOpenPartialHomeomorph.IsImage (L X) Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow (P X Y) 0 1 ⁻¹' L Y) Q₁ := by
  let A := V2.decoration X
  let B := V2.decoration Y
  have hnd := (decorated_nativeNondegenerate_iff G φ (P X Y) A B).1
    (roundGraphHeightPairData_nativeNondegenerate G φ X Y)
  have hA : range (j X) = L X := range_decoratedBraneParam G φ A
  have hB : range (j Y) = L Y := range_decoratedBraneParam G φ B
  let g' : HamiltonianChord (P X Y) (range (j X)) (range (j Y)) :=
    ⟨g.val, hA.symm ▸ g.property.1, hB.symm ▸ g.property.2.1, g.property.2.2⟩
  obtain ⟨χ, Q, hx, hzero, _, _, _, h₀, h₁, _⟩ :=
    exists_chordFlow_endDarbouxChart (P X Y) hσ hnd g'
  obtain ⟨ψ, hx', U, _, hψ₀, hframe, hplanes⟩ :=
    exists_normalized_partialChart χ hx hzero (tangentSpaceCastModel Iₛ (g.val chordStart))
  refine ⟨ψ, hx', (boundaryPlane _).map U.toLinearMap, Q.map U.toLinearMap,
    hψ₀, hframe, ?_, ?_⟩
  · rw [← hA]
    exact hplanes _ _ h₀
  · rw [← hB]
    exact hplanes _ _ h₁

end JainFirst.Floer.V4

module

public import JainFirst.Pairwise.TrineSpatialClosedChainThomGeometry
import all JainFirst.Pairwise.TrineSpatialHeightCommonWeight

/-!
# Energy and full native index of closed chains

For the prescribed first-height Hamiltonian, one positive weight interval
works for every compatible datum that is round near the four physical
chords. On this interval, the energy of every finite closed matched chain
is π times the sum of its actual completed spatial section indices.

The proof constructs the determinant-section squares for those actual
indices, identifies their total Thom winding with the original closed
polygon class, and cancels the matched physical chord corrections.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Complex Function Manifold Set TauCeti
open scoped BigOperators Manifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TrineReindex TrineThomChain TiltedTorus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- A weight interval chosen before the compatible datum gives the exact
energy-index identity on every finite closed matched chain of original
strips, with the original completed spatial operators at certified
transports. Stationary components are allowed. -/
theorem exists_trineHeight_family_uniform_closedChain_energy_index
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (N : ℕ) (inputs outputs : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
        (u : ∀ i, Strip D (inputs i) (outputs i))
        (T : ∀ i, StripProductTransport (trineSpatialIndexedMap (u i).map))
        (index : Fin (N + 1) → ℤ),
        (∀ i j, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap (u i).map) j) ((T i).coords j).matrix) →
        (∀ i, TrineSpatialSectionHasIndex (u i) (T i) δ (index i)) →
        (∀ i : Fin N, inputs i.castSucc = outputs i.succ) →
        inputs (Fin.last N) = outputs 0 →
        (∑ i, (u i).energy) = Real.pi * ((∑ i, index i : ℤ) : ℝ) := by
  classical
  obtain ⟨C⟩ := exists_trineChordEndNormalization ε hε hπ
  obtain ⟨κ₀, hκ₀, hPhase⟩ := exists_trineHeight_family_uniform_actualIndex_cappedPhase ε hε hπ
  obtain ⟨κ₁, hκ₁, hAngle⟩ := exists_trineHeight_family_uniform_actualIndex_boundaryAngle ε hε hπ C
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, fun D hH hRound δ hδ hδκ ↦ ?_⟩
  intro N inputs outputs u T index hCert hIndex hMatch hClosed
  let form := trineSpatialEuclideanForm (u 0).map (T 0) D
  have hform := trineSpatialEuclideanForm_apply (u 0).map (T 0) D
  have hData (i : Fin (N + 1)) :
      ∃ R : TrineSpatialHeightModelReadout (u i) (T i)
          (trineHeightEndLabels ε hε hπ hH (inputs i) (outputs i)),
        Nonempty (TrineSpatialGeometricIndexData C form hform R (index i)) := by
    obtain ⟨R, _, hR⟩ := hPhase D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _))
      (inputs i) (outputs i) (u i) (T i) (hCert i)
    exact ⟨R, nonempty_trineSpatialGeometricIndexData C form hform R (index i)
      (trineHeightEndLabels_apply ε hε hπ hH (inputs i) (outputs i))
      (hAngle D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _))
        (inputs i) (outputs i) (u i) (T i) (hCert i)
        (trineHeightEndLabels ε hε hπ hH (inputs i) (outputs i))
        (trineHeightEndLabels_apply ε hε hπ hH (inputs i) (outputs i)) R (index i)
        (hR (index i) (hIndex i)))⟩
  choose R hG using hData
  let G (i : Fin (N + 1)) := Classical.choice (hG i)
  exact trineSpatial_geometricIndexData_closedChain_energy hε hπ C form hform hH
    inputs outputs u G hMatch hClosed

end JainFirst.Pairwise.TrineAmbient

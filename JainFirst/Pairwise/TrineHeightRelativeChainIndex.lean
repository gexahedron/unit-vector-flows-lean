module

public import JainFirst.Pairwise.TrineSpatialRelativeChainThomGeometry
import all JainFirst.Pairwise.TrineSpatialHeightCommonWeight

/-!
# Relative energy and full native index of matched chains

One positive weight interval is chosen before the compatible datum. On this
interval the original energy difference between a source strip and any
nonempty chain with the same exterior chords is π times the difference of
their actual completed spatial indices. The proof uses the genuine closed
source-minus-chain class and does not assume class conservation.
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

/-- A common weight interval gives the relative energy-index identity for
any actual source and matched finite chain. The original source class may
differ from the sum of the chain classes. Stationary components are allowed. -/
theorem exists_trineHeight_family_uniform_relativeChain_energy_index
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
        (T : StripProductTransport (trineSpatialIndexedMap u.map)) (m : ℤ),
        (∀ j, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix) →
        TrineSpatialSectionHasIndex u T δ m →
        ∀ (N : ℕ) (inputs outputs : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
          (v : ∀ i, Strip D (inputs i) (outputs i))
          (S : ∀ i, StripProductTransport (trineSpatialIndexedMap (v i).map))
          (index : Fin (N + 1) → ℤ),
          (∀ i j, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (v i).map) j) ((S i).coords j).matrix) →
          (∀ i, TrineSpatialSectionHasIndex (v i) (S i) δ (index i)) →
          output = outputs 0 →
          (∀ i : Fin N, inputs i.castSucc = outputs i.succ) →
          inputs (Fin.last N) = input →
          u.energy - (∑ i, (v i).energy) = Real.pi * ((m - ∑ i, index i : ℤ) : ℝ) := by
  classical
  obtain ⟨C⟩ := exists_trineChordEndNormalization ε hε hπ
  obtain ⟨κ₀, hκ₀, hPhase⟩ := exists_trineHeight_family_uniform_actualIndex_cappedPhase ε hε hπ
  obtain ⟨κ₁, hκ₁, hAngle⟩ := exists_trineHeight_family_uniform_actualIndex_boundaryAngle ε hε hπ C
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, fun D hH hRound δ hδ hδκ ↦ ?_⟩
  intro input output u T m hCert hIndex N inputs outputs v S index hCerts hIndices hOut hMatch hIn
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hData {a b : HamiltonianChord D globalTrine globalEquators}
      (w : Strip D a b) (R : StripProductTransport (trineSpatialIndexedMap w.map)) (n : ℤ)
      (hR : ∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap w.map) j) (R.coords j).matrix)
      (hn : TrineSpatialSectionHasIndex w R δ n) :
      ∃ Q : TrineSpatialHeightModelReadout w R (trineHeightEndLabels ε hε hπ hH a b),
        Nonempty (TrineSpatialGeometricIndexData C form hform Q n) := by
    obtain ⟨Q, _, hQ⟩ := hPhase D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _)) a b w R hR
    exact ⟨Q, nonempty_trineSpatialGeometricIndexData C form hform Q n
      (trineHeightEndLabels_apply ε hε hπ hH a b)
      (hAngle D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _)) a b w R hR
        (trineHeightEndLabels ε hε hπ hH a b)
        (trineHeightEndLabels_apply ε hε hπ hH a b) Q n (hQ n hn))⟩
  obtain ⟨Q, ⟨G⟩⟩ := hData u T m hCert hIndex
  have hFamily (i : Fin (N + 1)) := hData (v i) (S i) (index i) (hCerts i) (hIndices i)
  choose Qs hGs using hFamily
  let Gs (i : Fin (N + 1)) := Classical.choice (hGs i)
  exact trineSpatial_geometricIndexData_relativeChain_energy hε hπ C form hform hH
    G Gs hOut hMatch hIn

end JainFirst.Pairwise.TrineAmbient

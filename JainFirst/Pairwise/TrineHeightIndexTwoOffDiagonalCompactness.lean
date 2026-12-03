module

public import JainFirst.Pairwise.TrineHeightCriticalEnergyCompactness
public import JainFirst.Pairwise.TrineHeightWholeBrokenPairsFinite
import all JainFirst.Floer.StripTopologyCore

/-!
# Original off-diagonal compactness in index two

Distinct original endpoint chords exclude the sole critical concentration
configuration. Every actual full-index-two sequence with these fixed ends
therefore has an original smooth broken-strip limit with one or two levels.
The original energy and integral class are conserved. If there are two
levels, both are isolated in the original translation quotient, and the
entire possible original isolated-pair carrier is finite.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Without an energy-bound input, every actual index-two sequence with
distinct ends has original smooth breaking into one or two levels. The
weight interval precedes the datum, the full original energy and class
are retained, and the entire possible isolated-pair carrier is finite. -/
theorem exists_trineHeight_family_uniform_indexTwo_offDiagonal_compactness
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (v : Strip D input output), v.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity v δ)) →
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output), input ≠ output →
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 2) →
        Finite (TrineBrokenIsolatedPair input output) ∧
        (∀ n, (u n).energy = (u 0).energy) ∧ (∀ n, (u n).Nonstationary) ∧
        ∃ (σ : ℕ → ℕ) (b : BrokenStrip input output),
          StrictMono σ ∧ StripConvergesWithoutBubbles (u ∘ σ) b ∧
          1 ≤ b.length ∧ b.length ≤ 2 ∧ b.energy = (u 0).energy ∧
          (b.length = 2 → ∀ i,
            IsOpen ({(stripPoint D (b.chord i.succ) (b.chord i.castSucc)
              ⟨b.level i, b.nonstationary i⟩)} :
                Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc)))) := by
  obtain ⟨κC, hκC, hCompact⟩ :=
    exists_trineHeight_family_uniform_indexTwo_concentration_alternative ε hε hπ
  obtain ⟨κF, hκF, hFinite⟩ :=
    exists_trineHeight_family_uniform_brokenPairs_finite ε hε hπ
  refine ⟨min κC κF, lt_min hκC hκF, ?_⟩
  intro D hH hRound δ hδ hδκ hSelected input output u hDifferent hIndex
  have hFin := hFinite D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _))
    hSelected input output
  obtain ⟨hEnergy, hNonstationary, hAlternative⟩ :=
    hCompact D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _)) hSelected u hIndex
  refine ⟨hFin, hEnergy, hNonstationary, ?_⟩
  rcases hAlternative with hBroken | hCritical
  · exact hBroken
  · obtain ⟨P⟩ := hCritical
    exact (hDifferent P.source_ends).elim

end JainFirst.Pairwise.TrineAmbient

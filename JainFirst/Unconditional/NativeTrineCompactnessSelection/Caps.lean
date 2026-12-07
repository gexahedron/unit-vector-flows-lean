module

public import JainFirst.Pairwise.TrineHeightIndexTwoProfilesSelected
public import JainFirst.Pairwise.TrineHeightCriticalEnergyCompactness
public import JainFirst.Pairwise.TrineHeightRelativeChainIndex

/-!
# Datum-independent caps for the original local-S compactness consumers

The three caps are chosen from the published theorems before a local datum,
Hilbert parameter, packet or strip sequence is supplied. Their minimum can
therefore be used by the one initial ordinary selector. No retained weight
is decreased after its packet has been selected.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineCompactnessSelection

open Pairwise.TrineAmbient

set_option autoImplicit false

/-- The published cap for concentration-free selected index-two chains. -/
def selectedChainCap (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) : ℝ :=
  Classical.choose (exists_trineHeight_family_uniform_selected_indexTwo_chain ε hε hπ)

theorem selectedChainCap_pos (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    0 < selectedChainCap ε hε hπ :=
  (Classical.choose_spec
    (exists_trineHeight_family_uniform_selected_indexTwo_chain ε hε hπ)).1

/-- The published cap for the full index-two concentration alternative. -/
def concentrationCap (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) : ℝ :=
  Classical.choose (exists_trineHeight_family_uniform_indexTwo_concentration_alternative ε hε hπ)

theorem concentrationCap_pos (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    0 < concentrationCap ε hε hπ :=
  (Classical.choose_spec
    (exists_trineHeight_family_uniform_indexTwo_concentration_alternative ε hε hπ)).1

/-- The published cap for the actual relative-chain energy-index law. -/
def relativeChainCap (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) : ℝ :=
  Classical.choose (exists_trineHeight_family_uniform_relativeChain_energy_index ε hε hπ)

theorem relativeChainCap_pos (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    0 < relativeChainCap ε hε hπ :=
  (Classical.choose_spec
    (exists_trineHeight_family_uniform_relativeChain_energy_index ε hε hπ)).1

/-- One positive cap, still independent of the later selected datum. -/
def compactnessCap (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) : ℝ :=
  min (selectedChainCap ε hε hπ)
    (min (concentrationCap ε hε hπ) (relativeChainCap ε hε hπ))

theorem compactnessCap_pos (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    0 < compactnessCap ε hε hπ :=
  lt_min (selectedChainCap_pos ε hε hπ)
    (lt_min (concentrationCap_pos ε hε hπ) (relativeChainCap_pos ε hε hπ))

theorem compactnessCap_le_selectedChainCap (ε : ℝ) (hε : 0 < ε)
    (hπ : ε < Real.pi) : compactnessCap ε hε hπ ≤ selectedChainCap ε hε hπ :=
  min_le_left _ _

theorem compactnessCap_le_concentrationCap (ε : ℝ) (hε : 0 < ε)
    (hπ : ε < Real.pi) : compactnessCap ε hε hπ ≤ concentrationCap ε hε hπ :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem compactnessCap_le_relativeChainCap (ε : ℝ) (hε : 0 < ε)
    (hπ : ε < Real.pi) : compactnessCap ε hε hπ ≤ relativeChainCap ε hε hπ :=
  (min_le_right _ _).trans (min_le_right _ _)

end JainFirst.Unconditional.NativeTrineCompactnessSelection

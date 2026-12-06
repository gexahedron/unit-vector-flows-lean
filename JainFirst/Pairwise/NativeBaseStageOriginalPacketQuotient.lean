module

public import JainFirst.Pairwise.NativeBaseStagePacketAmbientEndJets
public import JainFirst.Pairwise.NativeBaseStageRealizedQuotient
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

/-! Base native quotient coverage for an arbitrary already-given original
local packet at its own weight below the original base model cap. The
ambient end jets required by the realized slice are derived from that
packet, not from an extra cap or a new selection. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Pairwise.GraphCoefficients JainFirst.Pairwise.TrineAmbient
open JainFirst.Unconditional.OrdinaryStage NativeBaseStageRetained

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "B₁" => nativeStageBrane (∅ : Finset E)

local instance baseOriginalPacketSliceExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance baseOriginalPacketSliceManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- The nonstationary representative is covered by a realized slice at the
original analysis weight with the original vertex and empty-stage branes. -/
theorem exists_baseStage_realizedSlice_of_originalLocalPacket
    {ε δ cap rate : ℝ} {a : D → Vec3} {F : TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o) (hn : u.Nonstationary) :
    ∃ c : StripChart (P.data ∅) i o 4 δ,
      c.Realized (P.data ∅) i o B₀ B₁ ∧
      stripPoint (P.data ∅) i o ⟨u, hn⟩ ∈ c.quotientChart.target := by
  obtain ⟨_, hAcc, _⟩ := originalLocalPacket_nativeFields ε hε hπ rate δ F aL hPacket
  obtain ⟨baseRate, hEndRate, hEnds⟩ :=
    baseStage_ambientQuotientEndJets_of_originalLocalPacket G φ F aL P hPacket i o
  exact exists_baseStage_realizedSlice_of_endJets G φ P hε hπ hAcc.2.1 hPacket hCap hδcap
    hEndRate hEnds u hn

/-- Every quotient point for every full original product chord pair has
such a realized chart. The packet, member, weight and base-model cap are
universally supplied. Neither a smaller weight, an additional ambient
cap, nor selection by index or isolation is required. -/
theorem baseStage_realizedNativeQuotients_of_originalLocalPacket
    {ε δ cap rate : ℝ} {a : D → Vec3} {F : TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (P : OrdinaryStageFamily G φ a F aL) :
    ∀ (i o : mixedStageChord G (P.data ∅) ∅) (q : Floer.StripModuli i o),
      ∃ c : StripChart (P.data ∅) i o 4 δ,
        c.Realized (P.data ∅) i o B₀ B₁ ∧ q ∈ c.quotientChart.target := by
  intro i o q
  induction q using Quotient.inductionOn with
  | _ u =>
    exact exists_baseStage_realizedSlice_of_originalLocalPacket G φ P hε hπ hPacket hCap hδcap
      u.val u.property

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_baseStage_realizedSlice_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_baseStage_realizedSlice_of_originalLocalPacket

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseStage_realizedNativeQuotients_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseStage_realizedNativeQuotients_of_originalLocalPacket

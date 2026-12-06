module

public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.NativeBaseStagePacketIsolatedProductIndex

/-! Original-packet fit for the isolated base-stage index. The packet
projection does not replace the chart, the center or the chosen weight. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 TrineAmbient NativeInterface.V2 GraphCoefficients OrdinaryStageBase
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)

local notation "Chord" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

/-- Index one on the supplied original retained product choice. The
original packet supplies both pair acceptance and moving regularity. -/
theorem RetainedBaseProductChoice.isolated_index_one_of_originalLocalPacket
    {rate δ : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    {i o : Chord} {u : Strip (P.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u) (hu : u.Nonstationary)
    (hq : IsOpen (Set.singleton (stripPoint (P.data ∅) i o ⟨u, hu⟩) : Set (StripModuli i o))) :
    (fderiv ℝ Q.chart.sectionMap Q.center).IsFredholm ∧
      (fderiv ℝ Q.chart.sectionMap Q.center).index = 1 := by
  obtain ⟨_, hAcc, hOff⟩ :=
    originalLocalPacket_nativeFields ε P.local_pos P.local_lt_pi rate δ F aL hPacket
  exact RetainedBaseProductChoice.isolated_index_one_of_pairAcceptance G φ F aL P hAcc hOff Q hu hq

/-- The original product's usual realization/regularity statement, up to
the new isolated index clause about that very same chart. The choice of
the chart and centre is independent of the later isolation proof. -/
theorem exists_retainedBaseProduct_index_one_of_originalLocalPacket
    {rate δ : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (i o : Chord) (u : Strip (P.data ∅) i o) :
    ∃ C : StripSectionChart (P.data ∅) i o 4 δ,
      C.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅) ∧
      ∃ b ∈ C.core, C.map b = u.map ∧ C.sectionMap b = 0 ∧
        HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap b) b ∧
        Surjective (fderiv ℝ C.sectionMap b) ∧
        (∀ hu : u.Nonstationary, IsOpen (Set.singleton (stripPoint (P.data ∅) i o ⟨u, hu⟩)
          : Set (StripModuli i o)) →
          (fderiv ℝ C.sectionMap b).IsFredholm ∧ (fderiv ℝ C.sectionMap b).index = 1) := by
  obtain ⟨_, hAcc, hOff⟩ :=
    originalLocalPacket_nativeFields ε P.local_pos P.local_lt_pi rate δ F aL hPacket
  exact exists_retainedBaseProduct_index_one_of_isolated G φ F aL P hAcc hOff i o u

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.RetainedBaseProductChoice.isolated_index_one_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.RetainedBaseProductChoice.isolated_index_one_of_originalLocalPacket

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_retainedBaseProduct_index_one_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_retainedBaseProduct_index_one_of_originalLocalPacket

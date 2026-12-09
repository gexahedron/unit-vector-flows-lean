module

public import JainFirst.Unconditional.NativeInteriorCharts.ProperStratum
public import JainFirst.Unconditional.NativeInteriorCharts.BaseStratum

/-! One original common ordinary-stage selection supplies exactly the
native one-dimensional chart identifications at every proper and base
pair. The separately retained local trine is not changed or reselected. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRetained

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {a : Dart E → Vec3} {ε δ rate cap : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL) (hw : StageWeight G φ P δ)
  (Qbase : ∀ (i o : mixedStageChord G (P.data ∅) ∅)
      (u : Strip (P.data ∅) i o), RetainedBaseProductChoice G φ F aL P δ i o u)

local notation "Geom" s:max => NativeRetainedUnaryGeometry.Stage.geometry G φ P s
local notation "χ" s:max i:max => unaryInputs (Geom s) (none : Option (Finset E)) (some s) i
local notation "LabelClass" => NativeInterface.RelativeClass (mixedStageLabels G)

/-- The genuine classwise subspace homeomorphisms, on the exact same
proper selected sections and the exact original empty-stage product. -/
structure RetainedOrdinaryInteriorHomeomorphisms where
  proper : ∀ (s : Finset E) (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s) (B : LabelClass),
    ProperStageFullIndexTwoClass G φ P hw s hs i o B ≃ₜ
      (Geom s).OneDimensionalPolygons ![none,some s] (χ s i) o B
  base : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (B : LabelClass),
    BaseStageFullIndexTwoClass G φ P i o (Qbase i o) B ≃ₜ
      (Geom ∅).OneDimensionalPolygons ![none,some ∅] (χ ∅ i) o B

/-- The whole ordinary portion is obtained uniformly from the selected
regular sections, original packet and original base-model cap. -/
def retainedOrdinaryInteriorHomeomorphisms
    (hRegular : AllStripsRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap) :
    RetainedOrdinaryInteriorHomeomorphisms G φ P hw Qbase where
  proper s hs i o B := properStageFullIndexTwoClassHomeomorph G φ P hw s hs i o B hRegular
  base i o B := baseStageFullIndexTwoClassHomeomorph G φ P i o (Qbase i o) B hPacket hCap hδcap

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retainedOrdinaryInteriorHomeomorphisms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retainedOrdinaryInteriorHomeomorphisms

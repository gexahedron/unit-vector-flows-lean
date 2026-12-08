module

public import JainFirst.Unconditional.NativeInteriorCharts.Ordinary
public import JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum

/-! The paper's one-dimensional native interior strata on one
unchanged selection: all proper stages, the registered base product,
and the same local-S datum used by that ordinary family. -/

@[expose] public noncomputable section

open Function Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRetained JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {a : Dart E → Vec3} {ε δ rate cap : ℝ}
  {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL) (hw : StageWeight G φ P δ)
  (Qbase : ∀ (i o : mixedStageChord G (P.data ∅) ∅)
      (u : Strip (P.data ∅) i o), RetainedBaseProductChoice G φ F aL P δ i o u)

/-- In one retained selection the native full-index-two strata are
exactly the original proper and base one-dimensional polygon strata
(first component) and the original local-S one-dimensional polygon
stratum at every full chord pair and signed class (second component).
These are the canonical identifications, not new charts or selections.
The second component reads back literally as the original unary
quotient by `retainedTrineFullIndexTwoClassHomeomorph_apply_original`. -/
def retainedSelectedInteriorHomeomorphisms
    (hRegular : AllStripsRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap) :=
  Prod.mk
    (retainedOrdinaryInteriorHomeomorphisms G φ P hw Qbase hRegular hPacket hCap hδcap)
    (fun (i o : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators)) ↦
      retainedTrineFullIndexTwoClassHomeomorph F aL i o B hPacket)

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retainedSelectedInteriorHomeomorphisms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retainedSelectedInteriorHomeomorphisms

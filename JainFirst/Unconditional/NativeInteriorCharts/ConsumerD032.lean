module

public import JainFirst.Unconditional.NativeInteriorCharts.Selected
import all JainFirst.Floer.StripTopologyCore

/-!
# Literal readbacks of the retained native interior identification

The inherited construction identifies the full-index-two class strata with
the native one-dimensional polygon strata. These consumer lemmas expose both
directions of its original unary quotient map. At ordinary stages the class
readback uses the original inclusion into the global mixed-stage labels.
No datum, weight, section, product choice, representative or topology is selected
again here.
-/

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
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 180000

section Stage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
  (input output : mixedStageChord G (P.data s) s)
  (B : NativeInterface.RelativeClass (mixedStageLabels G))

local notation "Geom" => NativeRetainedUnaryGeometry.Stage.geometry G φ P s
local notation "UnaryQ" => NativeRetainedUnaryGeometry.Stage.quotientHomeomorph G φ P s input output
local notation "χ" => unaryInputs Geom (none : Option (Finset E)) (some s) input

/-- The class fibre at every stage, including the empty stage, is the
original full signed strip class transported to the original global labels. -/
theorem stripPoint_mem_stage_native_class_subspace
    (u : {v : Strip (P.data s) input output // v.Nonstationary}) :
    stripPoint (P.data s) input output u ∈
        stage_native_class_subspace G φ P s input output B ↔
      mixedStagePairClassMap G s u.val.polygonClass = B := by
  have hc := unaryQuotient_moduliClass_eq_stripClass
    (D := Geom) (a := (none : Option (Finset E))) (b := some s)
    (input := input) (output := output)
    (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P s none (some s))
    Floer.UnaryStrip.canonicalDomain
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some s)) u
  change (Geom).moduliClass ![none,some s] χ output
      ((UnaryQ).symm (stripPoint (P.data s) input output u)) =
      stripClassWithLabels Geom none (some s) u.val at hc
  change (Geom).moduliClass ![none,some s] χ output
      ((UnaryQ).symm (stripPoint (P.data s) input output u)) = B ↔ _
  rw [hc, ← NativeRetainedUnaryGeometry.Stage.class_transport G φ P s u.val]

variable {δ : ℝ} (hw : StageWeight G φ P δ) (hs : s ≠ ∅)
  (hRegular : AllStripsRegular G φ P hw)

/-- The proper-stage forward map is literally the inverse of the
original polygon-to-strip unary quotient identification. -/
theorem properStageFullIndexTwoClassHomeomorph_apply_original
    (q : ProperStageFullIndexTwoClass G φ P hw s hs input output B) :
    ((properStageFullIndexTwoClassHomeomorph G φ P hw s hs input output B
      hRegular q).val).val = (UnaryQ).symm q.val.val := rfl

/-- The proper-stage reverse map is the original unary identification,
with both original subspace restrictions simply forgotten. -/
theorem properStageFullIndexTwoClassHomeomorph_symm_apply_original
    (q : (Geom).OneDimensionalPolygons ![none,some s] χ output B) :
    (((properStageFullIndexTwoClassHomeomorph G φ P hw s hs input output B
      hRegular).symm q).val).val = (UnaryQ) q.val.val := rfl

end Stage

section Base

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε δ rate cap : ℝ}
  {F : TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)
  (input output : mixedStageChord G (P.data ∅) ∅)
  (productChoice : ∀ u : Strip (P.data ∅) input output,
    RetainedBaseProductChoice G φ F aL P δ input output u)
  (B : NativeInterface.RelativeClass (mixedStageLabels G))
  (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
  (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)

local notation "Geom" => NativeRetainedUnaryGeometry.Stage.geometry G φ P ∅
local notation "UnaryQ" => NativeRetainedUnaryGeometry.Stage.quotientHomeomorph G φ P ∅ input output
local notation "χ" => unaryInputs Geom (none : Option (Finset E)) (some ∅) input

/-- At the empty stage the forward map retains the supplied product
derivative and still reads back as the same original unary quotient. -/
theorem baseStageFullIndexTwoClassHomeomorph_apply_original
    (q : BaseStageFullIndexTwoClass G φ P input output productChoice B) :
    ((baseStageFullIndexTwoClassHomeomorph G φ P input output productChoice B
      hPacket hCap hδcap q).val).val = (UnaryQ).symm q.val.val := rfl

/-- The empty-stage reverse map is the original unary identification;
its product choice, full endpoints and original class are unchanged. -/
theorem baseStageFullIndexTwoClassHomeomorph_symm_apply_original
    (q : (Geom).OneDimensionalPolygons ![none,some ∅] χ output B) :
    (((baseStageFullIndexTwoClassHomeomorph G φ P input output productChoice B
      hPacket hCap hδcap).symm q).val).val = (UnaryQ) q.val.val := rfl

end Base

section Trine

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (F : TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)
  (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
  (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
  (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)

local notation "Geom" => NativeRetainedUnaryGeometry.Trine.geometry F aL
local notation "UnaryQ" => NativeRetainedUnaryGeometry.Trine.quotientHomeomorph F aL input output
local notation "χ" => unaryInputs Geom false true input

/-- Together with the inherited forward readback, this identifies both
directions of the local-S restriction with its original unary quotient. -/
theorem retainedTrineFullIndexTwoClassHomeomorph_symm_apply_original
    (q : (Geom).OneDimensionalPolygons ![false,true] χ output B) :
    (((retainedTrineFullIndexTwoClassHomeomorph F aL input output B hPacket).symm
      q).val).val = (UnaryQ) q.val.val := rfl

end Trine

end JainFirst.Unconditional.NativeInteriorCharts

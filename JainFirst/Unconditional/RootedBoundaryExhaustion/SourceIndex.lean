module

public import JainFirst.Unconditional.NativeInteriorCharts.ProperSlice
public import JainFirst.Unconditional.NativeInteriorCharts.BaseSlice
public import JainFirst.Unconditional.NativeInteriorCharts.StageClass
public import JainFirst.Unconditional.NativeInteriorCharts.StratumTransport
public import JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum
public import JainFirst.Unconditional.Extraction.Interface
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass
import all JainFirst.Floer.PolygonGluing
import all JainFirst.Unconditional.Extraction.Interface

/-!
# The admissible source has its exact original full index two

The native one-dimensional condition is transferred through the original
classwise unary quotient homeomorphism. The representative-wise chart
lemmas then read the index of the SAME `toStrip` value, including the
original base product and centre. No other strip representative is chosen.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RootedBoundaryExhaustion

open Floer Floer.V4 NativeInterface.V2 Analysis
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open _root_.JainFirst.Pairwise.NativeBaseStage
open _root_.JainFirst.Pairwise.NativeBaseStageRetained
open _root_.JainFirst.Pairwise.NativeOrdinaryCoherentIndex
open NativeInteriorCharts Extraction OrdinaryStage SelectedWeight StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Only the class proof is transported. The target point is the supplied
readback of the original source point, not a chosen orbit representative. -/
private theorem localModel_at_original_readback
    {X Y C : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (g : X → C) (B : C) (q : {x : X // g x = B})
    (hModel : LocalOpenModel q ℝ) {y : Y} (hy : e q.val = y) :
    ∃ hp : g (e.symm y) = B,
      LocalOpenModel (⟨y, hp⟩ : {y : Y // g (e.symm y) = B}) ℝ := by
  let er : {x : X // g x = B} ≃ₜ {y : Y // g (e.symm y) = B} :=
    e.subtype (fun x ↦ by simp only [e.symm_apply_apply])
  have h := (localOpenModel_homeomorph er q).2 hModel
  have hp : g (e.symm y) = B := by
    rw [← hy, e.symm_apply_apply]
    exact q.property
  refine ⟨hp, ?_⟩
  have heq : er q = (⟨y, hp⟩ : {y : Y // g (e.symm y) = B}) := Subtype.ext hy
  rwa [heq] at h

section Ordinary

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ cap : ℝ}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)

/-- Every admissible native source configuration has index two on its
actual original readback. The empty-stage readout uses exactly the supplied
`Q`; every proper-stage readout uses exactly the retained selected section. -/
theorem ordinary_admissible_actual_index_two
    (hRegular : RetainedRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    {s : Finset E} {input output : mixedStageChord G (P.data s) s}
    {B : NativeInterface.RelativeClass (mixedStageLabels G)}
    (u : (NativeRetainedUnaryGeometry.Stage.geometry G φ P s).Configurations
      ![none, some s]
      (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) none (some s) input) output)
    (hu : u ∈ admissible (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
      ![none, some s]
      (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) none (some s) input) output B) :
    retainedIndex G φ F aL P hw Q
      (NativeRetainedUnaryGeometry.Stage.toStrip G φ P s input output u).val = 2 := by
  obtain ⟨q, hq⟩ := hu
  let e := NativeRetainedUnaryGeometry.Stage.quotientHomeomorph G φ P s input output
  let g := (NativeRetainedUnaryGeometry.Stage.geometry G φ P s).moduliClass
    ![none, some s]
    (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) none (some s) input) output
  let v := NativeRetainedUnaryGeometry.Stage.toStrip G φ P s input output u
  have hPoint : e q.val.val = stripPoint (P.data s) input output v := by
    rw [← hq]
    exact NativeRetainedUnaryGeometry.Stage.quotientHomeomorph_apply G φ P s input output u
  have hNativeModel : LocalOpenModel q.val ℝ := q.property
  obtain ⟨hp, hModel⟩ := localModel_at_original_readback e g B q.val hNativeModel hPoint
  have hOpen := isOpen_stage_native_class_subspace G φ P s input output B
  by_cases hs : s = ∅
  · subst s
    rw [retainedIndex_base]
    exact (base_stage_localInterval_iff_retained_full_index_two G φ P hPacket hCap hδcap
      v.val v.property (Q input output v.val) hOpen hp).1 hModel
  · rw [retainedIndex_proper G φ F aL P hw Q hs]
    have hAll : AllStripsRegular G φ P hw :=
      fun s hs i o u ↦ surjective_selectedSection_of_retainedRegular G φ P hw hRegular s hs i o u
    exact (proper_stage_localInterval_iff_selected_full_index_two G φ P hw hAll hs
      v.val v.property hOpen hp).1 hModel

end Ordinary

section Trine

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)

/-- Local-S admissibility supplies a certified transport and tails with
full spatial index two for this very original native readback strip. -/
theorem trine_admissible_actual_index_two
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    {input output : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators)}
    (u : (NativeRetainedUnaryGeometry.Trine.geometry F aL).Configurations ![false, true]
      (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true input) output)
    (hu : u ∈ admissible (NativeRetainedUnaryGeometry.Trine.geometry F aL) ![false, true]
      (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true input) output B) :
    RetainedTrineActualFullIndexTwo F aL
      (NativeRetainedUnaryGeometry.Trine.toStrip F aL input output u).val δ := by
  obtain ⟨q, hq⟩ := hu
  let e := NativeRetainedUnaryGeometry.Trine.quotientHomeomorph F aL input output
  let g := (NativeRetainedUnaryGeometry.Trine.geometry F aL).moduliClass ![false, true]
    (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true input) output
  let v := NativeRetainedUnaryGeometry.Trine.toStrip F aL input output u
  have hPoint : e q.val.val = stripPoint (F.data aL) input output v := by
    rw [← hq]
    exact NativeRetainedUnaryGeometry.Trine.quotientHomeomorph_apply F aL input output u
  have hNativeModel : LocalOpenModel q.val ℝ := q.property
  obtain ⟨hp, hModel⟩ := localModel_at_original_readback e g B q.val hNativeModel hPoint
  exact (retained_trine_representative_localInterval_iff_index_two F aL hPacket v
    (isOpen_retained_trine_native_class_subspace F aL input output B) hp).1 hModel

end Trine

end JainFirst.Unconditional.RootedBoundaryExhaustion

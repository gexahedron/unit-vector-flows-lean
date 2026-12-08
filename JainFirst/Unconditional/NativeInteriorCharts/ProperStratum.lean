module

public import JainFirst.Unconditional.NativeInteriorCharts.ProperSlice
public import JainFirst.Unconditional.NativeInteriorCharts.StageClass
public import JainFirst.Unconditional.NativeInteriorCharts.StratumTransport
public import JainFirst.Floer.PolygonGluing
import all JainFirst.Floer.StripTopologyCore

/-! The paper's native class-B regular index-two stratum at each
proper ordinary stage is exactly the native one-dimensional stratum. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
  (s : Finset E) (hs : s ≠ ∅)
  (input output : mixedStageChord G (P.data s) s)
  (B : NativeInterface.RelativeClass (mixedStageLabels G))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Geom" => NativeRetainedUnaryGeometry.Stage.geometry G φ P s
local notation "UnaryQ" => NativeRetainedUnaryGeometry.Stage.quotientHomeomorph G φ P s input output
local notation "χ" => unaryInputs Geom (none : Option (Finset E)) (some s) input
local notation "S" => stage_native_class_subspace G φ P s input output B
local notation "N" => Subtype (fun u : Floer.Strip (D := P.data s) input output ↦ Floer.Strip.Nonstationary u)

/-- The class fibre of original nonstationary native quotient points
whose original selected full derivative has index two. This uses no
alternative derivative or parameter. -/
abbrev ProperStageFullIndexTwoClass :=
  {q : S // ∃ u : N, stripPoint (P.data s) input output u = q.val ∧
      (selectedSection G φ P hw hs u.val).linearization.index = 2}

/-- At every representative, the same class-fibre native topology
detects exactly full index two of the retained original section. -/
theorem proper_stage_class_interval_iff_index_two
    (hRegular : AllStripsRegular G φ P hw) (q : S) :
    LocalOpenModel q ℝ ↔
      ∃ u : N, stripPoint (P.data s) input output u = q.val ∧
        (selectedSection G φ P hw hs u.val).linearization.index = 2 := by
  have hS := isOpen_stage_native_class_subspace G φ P s input output B
  have here (u : N) (hu : stripPoint (P.data s) input output u = q.val) :
      LocalOpenModel q ℝ ↔ (selectedSection G φ P hw hs u.val).linearization.index = 2 := by
    have hmem : stripPoint (P.data s) input output u ∈ S := by rw [hu]; exact q.property
    have h := proper_stage_localInterval_iff_selected_full_index_two G φ P hw hRegular hs
      u.val u.property hS hmem
    have hq : (⟨stripPoint (P.data s) input output u,hmem⟩ : S) = q := Subtype.ext hu
    rw [hq] at h
    exact h
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Quotient.exists_rep q.val
    exact ⟨u,hu,(here u hu).1 h⟩
  · rintro ⟨u,hu,hI⟩
    exact (here u hu).2 hI

/-- Restriction of the same canonical unary identification to the exact
two original class-index strata, with their original induced topologies. -/
def properStageFullIndexTwoClassHomeomorph
    (hRegular : AllStripsRegular G φ P hw) :
    ProperStageFullIndexTwoClass G φ P hw s hs input output B ≃ₜ
      (Geom).OneDimensionalPolygons ![none,some s] χ output B :=
  (classwiseLocalIntervalHomeomorph UnaryQ ((Geom).moduliClass ![none,some s] χ output) B
    (fun q ↦ ∃ u : N, stripPoint (P.data s) input output u = q.val ∧
      (selectedSection G φ P hw hs u.val).linearization.index = 2)
    (proper_stage_class_interval_iff_index_two G φ P hw s hs input output B hRegular)).symm

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.proper_stage_class_interval_iff_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.proper_stage_class_interval_iff_index_two

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.properStageFullIndexTwoClassHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.properStageFullIndexTwoClassHomeomorph

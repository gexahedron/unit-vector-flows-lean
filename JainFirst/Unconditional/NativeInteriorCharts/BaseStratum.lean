module

public import JainFirst.Unconditional.NativeInteriorCharts.BaseSlice
public import JainFirst.Unconditional.NativeInteriorCharts.StageClass
public import JainFirst.Unconditional.NativeInteriorCharts.StratumTransport
public import JainFirst.Floer.PolygonGluing
import all JainFirst.Floer.StripTopologyCore

/-! The original base stratum homeomorphism restricts the canonical unary
identification on the same class and the same exact product selection. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Unconditional.OrdinaryStage JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.NativeBaseStageRetained

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {a : Dart E → Vec3} {ε δ rate cap : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL)
  (input output : mixedStageChord G (P.data ∅) ∅)
  (productChoice : ∀ u : Strip (P.data ∅) input output,
    RetainedBaseProductChoice G φ F aL P δ input output u)
  (B : NativeInterface.RelativeClass (mixedStageLabels G))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Geom" => NativeRetainedUnaryGeometry.Stage.geometry G φ P ∅
local notation "UnaryQ" => NativeRetainedUnaryGeometry.Stage.quotientHomeomorph G φ P ∅ input output
local notation "χ" => unaryInputs Geom (none : Option (Finset E)) (some ∅) input
local notation "S" => stage_native_class_subspace G φ P ∅ input output B
local notation "N" => Subtype (fun u : Floer.Strip (D := P.data ∅) input output ↦ Floer.Strip.Nonstationary u)

/-- Exact class-B quotient points of nonstationary strips whose actual
retained full product derivative has index two. -/
abbrev BaseStageFullIndexTwoClass :=
  {q : S // ∃ u : N, stripPoint (P.data ∅) input output u = q.val ∧
      let p := productChoice u.val
      (fderiv ℝ p.chart.sectionMap p.center).index = 2}

/-- Every representative gives the same classwise dimension test in the
actual quotient. This proves the reverse direction without assuming any
abstract index invariance of arbitrary charts. -/
theorem base_stage_class_interval_iff_index_two
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap) (q : S) :
    LocalOpenModel q ℝ ↔
      ∃ u : N, stripPoint (P.data ∅) input output u = q.val ∧
        let p := productChoice u.val
        (fderiv ℝ p.chart.sectionMap p.center).index = 2 := by
  have hS := isOpen_stage_native_class_subspace G φ P ∅ input output B
  have here (u : N) (hu : stripPoint (P.data ∅) input output u = q.val) :
      LocalOpenModel q ℝ ↔
        let p := productChoice u.val
        (fderiv ℝ p.chart.sectionMap p.center).index = 2 := by
    have hmem : stripPoint (P.data ∅) input output u ∈ S := by rw [hu]; exact q.property
    have h := base_stage_localInterval_iff_retained_full_index_two G φ P hPacket hCap hδcap
      u.val u.property (productChoice u.val) hS hmem
    have hq : (⟨stripPoint (P.data ∅) input output u,hmem⟩ : S) = q := Subtype.ext hu
    rw [hq] at h
    exact h
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Quotient.exists_rep q.val
    exact ⟨u,hu,(here u hu).1 h⟩
  · rintro ⟨u,hu,hI⟩
    exact (here u hu).2 hI

/-- The exact two-stage restriction of the paper's canonical unary
quotient on the empty stage, with the two original subspace topologies. -/
def baseStageFullIndexTwoClassHomeomorph
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap) :
    BaseStageFullIndexTwoClass G φ P input output productChoice B ≃ₜ
      (Geom).OneDimensionalPolygons ![none,some ∅] χ output B :=
  (classwiseLocalIntervalHomeomorph UnaryQ ((Geom).moduliClass ![none,some ∅] χ output) B
    (fun q ↦ ∃ u : N, stripPoint (P.data ∅) input output u = q.val ∧
      let p := productChoice u.val
      (fderiv ℝ p.chart.sectionMap p.center).index = 2)
    (base_stage_class_interval_iff_index_two G φ P input output productChoice B hPacket hCap hδcap)).symm

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.base_stage_class_interval_iff_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.base_stage_class_interval_iff_index_two

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.baseStageFullIndexTwoClassHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.baseStageFullIndexTwoClassHomeomorph

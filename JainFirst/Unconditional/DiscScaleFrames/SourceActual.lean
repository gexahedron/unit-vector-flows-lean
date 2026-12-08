module

public import JainFirst.Unconditional.DiscScaleFrames.SourceFamily
public import JainFirst.Unconditional.DiscScaleFrames.OrdinarySourceGauge
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePositiveScaleSourceGaugeW
import all Mathlib.Basic.Real.Basic

/-!
# Source scale frames on every original face of the same W

One produced native gauge family is retained for each actual ordinary or
local-S row.  All measured maps below use that very family, the original
weight, and the original source encodings.  The ordinary stage is arbitrary,
so this includes the base stage and all proper stages without a new choice
of local data.  The local-S family is the literal retained local member.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open _root_.JainFirst.Unconditional.DiscScaleFrames
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open GluingProjectionGauge

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pos" => Ioi (0 : ℝ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)

section Ordinary

variable (stage : Finset E) (c : RetainedOrdinaryDiscCarrier P stage)
  (node : ℝ) (hw : StageWeight G φ P δ) (a₀ : Pos)

/-- Retain the actual produced ordinary gauge once, for all later source,
equation and correction comparisons. -/
def actualOrdinarySourceGauge :
    ContinuousWeightedSourceGaugeFamily (W.positiveScaleOrdinarySourcePlanes stage c node) a₀ :=
  Classical.choose (W.exists_actual_positiveScaleOrdinarySourceGauge stage c node hw a₀)

theorem actualOrdinarySourceGauge_exterior
    (a : (W.actualOrdinarySourceGauge stage c node hw a₀).neighborhood)
    (z : ℝ × ℝ) (hz : 1/4 ≤ |z.1-node|) :
    ((W.actualOrdinarySourceGauge stage c node hw a₀).gauge a).forward.toFun z = 1 :=
  Classical.choose_spec (W.exists_actual_positiveScaleOrdinarySourceGauge stage c node hw a₀)
    a z hz

/-- The measured source identification of the same original ordinary row. -/
def ordinarySourceMap
    (a : (W.actualOrdinarySourceGauge stage c node hw a₀).neighborhood) :
    FaceConformalW1p c.2.1 node a₀.val δ
        (W.ordinaryMeasured stage c node a₀.val a₀.property).native.chart.planes ≃L[ℝ]
      FaceConformalW1p c.2.1 node a.val.val δ
        (W.ordinaryMeasured stage c node a.val.val a.val.property).native.chart.planes :=
  sourceFamilyMap (fun ε : Pos ↦ W.ordinaryMeasured stage c node ε.val ε.property)
    (W.actualOrdinarySourceGauge stage c node hw a₀) hw.1.le a

theorem ordinarySourceMap_base :
    W.ordinarySourceMap stage c node hw a₀
        ⟨a₀,(W.actualOrdinarySourceGauge stage c node hw a₀).base_mem⟩ =
      ContinuousLinearEquiv.refl ℝ (FaceConformalW1p c.2.1 node a₀.val δ
        (W.ordinaryMeasured stage c node a₀.val a₀.property).native.chart.planes) :=
  sourceFamilyMap_base (fun ε : Pos ↦ W.ordinaryMeasured stage c node ε.val ε.property)
    (W.actualOrdinarySourceGauge stage c node hw a₀) hw.1.le

/-- Continuity reads the exact measured maps in their original common
jet carrier, with the original base source as domain. -/
theorem continuous_ordinarySourceMap_reader :
    Continuous (fun a : (W.actualOrdinarySourceGauge stage c node hw a₀).neighborhood ↦
      (FaceConformalW1p c.2.1 node a.val.val δ
        (W.ordinaryMeasured stage c node a.val.val a.val.property).native.chart.planes).subtypeL.comp
          (W.ordinarySourceMap stage c node hw a₀ a).toContinuousLinearMap) :=
  continuous_sourceFamilyMap_reader
    (fun ε : Pos ↦ W.ordinaryMeasured stage c node ε.val ε.property)
    (W.actualOrdinarySourceGauge stage c node hw a₀) hw.1.le

/-- A genuine neighbourhood of the fixed positive scale controls both
directions of this same ordinary source identification. -/
theorem exists_ordinarySourceMap_local_bound :
    ∃ B > (0:ℝ), ∃ U : Set (W.actualOrdinarySourceGauge stage c node hw a₀).neighborhood,
      IsOpen U ∧
      (⟨a₀,(W.actualOrdinarySourceGauge stage c node hw a₀).base_mem⟩ :
        (W.actualOrdinarySourceGauge stage c node hw a₀).neighborhood) ∈ U ∧
      ∀ a ∈ U,
        ‖(W.ordinarySourceMap stage c node hw a₀ a).toContinuousLinearMap‖ ≤ B ∧
        ‖(W.ordinarySourceMap stage c node hw a₀ a).symm.toContinuousLinearMap‖ ≤ B :=
  exists_sourceFamilyMap_local_bound
    (fun ε : Pos ↦ W.ordinaryMeasured stage c node ε.val ε.property)
    (W.actualOrdinarySourceGauge stage c node hw a₀) hw.1.le

end Ordinary

section LocalS

variable (x : HamiltonianChord (F.data aL) globalTrine globalEquators) (side : Bool)
  (b : RetainedOriginalTrineFaceFibre F aL x side) (node : ℝ)
  (hεL : 0 < εL) (hπ : εL < Real.pi) (a₀ : Pos)

/-- The gauge for the literal local-S row of the very same W. -/
def actualTrineSourceGauge :
    ContinuousWeightedSourceGaugeFamily (W.positiveScaleTrineSourcePlanes x side b node) a₀ :=
  Classical.choose (W.exists_actual_positiveScaleTrineSourceGauge x side b node hεL hπ a₀)

theorem actualTrineSourceGauge_exterior
    (a : (W.actualTrineSourceGauge x side b node hεL hπ a₀).neighborhood)
    (z : ℝ × ℝ) (hz : 1/4 ≤ |z.1-node|) :
    ((W.actualTrineSourceGauge x side b node hεL hπ a₀).gauge a).forward.toFun z = 1 :=
  Classical.choose_spec (W.exists_actual_positiveScaleTrineSourceGauge x side b node hεL hπ a₀)
    a z hz

/-- The measured source map for the retained local-S fibre. -/
def trineSourceMap (hδ : 0 ≤ δ)
    (a : (W.actualTrineSourceGauge x side b node hεL hπ a₀).neighborhood) :
    FaceConformalW1p side node a₀.val δ
        (W.trineMeasured x side b node a₀.val a₀.property).native.chart.planes ≃L[ℝ]
      FaceConformalW1p side node a.val.val δ
        (W.trineMeasured x side b node a.val.val a.val.property).native.chart.planes :=
  sourceFamilyMap (fun ε : Pos ↦ W.trineMeasured x side b node ε.val ε.property)
    (W.actualTrineSourceGauge x side b node hεL hπ a₀) hδ a

theorem trineSourceMap_base (hδ : 0 ≤ δ) :
    W.trineSourceMap x side b node hεL hπ a₀ hδ
        ⟨a₀,(W.actualTrineSourceGauge x side b node hεL hπ a₀).base_mem⟩ =
      ContinuousLinearEquiv.refl ℝ (FaceConformalW1p side node a₀.val δ
        (W.trineMeasured x side b node a₀.val a₀.property).native.chart.planes) :=
  sourceFamilyMap_base (fun ε : Pos ↦ W.trineMeasured x side b node ε.val ε.property)
    (W.actualTrineSourceGauge x side b node hεL hπ a₀) hδ

theorem continuous_trineSourceMap_reader (hδ : 0 ≤ δ) :
    Continuous (fun a : (W.actualTrineSourceGauge x side b node hεL hπ a₀).neighborhood ↦
      (FaceConformalW1p side node a.val.val δ
        (W.trineMeasured x side b node a.val.val a.val.property).native.chart.planes).subtypeL.comp
          (W.trineSourceMap x side b node hεL hπ a₀ hδ a).toContinuousLinearMap) :=
  continuous_sourceFamilyMap_reader
    (fun ε : Pos ↦ W.trineMeasured x side b node ε.val ε.property)
    (W.actualTrineSourceGauge x side b node hεL hπ a₀) hδ

theorem exists_trineSourceMap_local_bound (hδ : 0 ≤ δ) :
    ∃ B > (0:ℝ), ∃ U : Set (W.actualTrineSourceGauge x side b node hεL hπ a₀).neighborhood,
      IsOpen U ∧
      (⟨a₀,(W.actualTrineSourceGauge x side b node hεL hπ a₀).base_mem⟩ :
        (W.actualTrineSourceGauge x side b node hεL hπ a₀).neighborhood) ∈ U ∧
      ∀ a ∈ U,
        ‖(W.trineSourceMap x side b node hεL hπ a₀ hδ a).toContinuousLinearMap‖ ≤ B ∧
        ‖(W.trineSourceMap x side b node hεL hπ a₀ hδ a).symm.toContinuousLinearMap‖ ≤ B :=
  exists_sourceFamilyMap_local_bound
    (fun ε : Pos ↦ W.trineMeasured x side b node ε.val ε.property)
    (W.actualTrineSourceGauge x side b node hεL hπ a₀) hδ

end LocalS

end JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.ordinarySourceMap_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.ordinarySourceMap_base

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.continuous_ordinarySourceMap_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.continuous_ordinarySourceMap_reader

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinarySourceMap_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinarySourceMap_local_bound

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.trineSourceMap_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.trineSourceMap_base

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.continuous_trineSourceMap_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.continuous_trineSourceMap_reader

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_trineSourceMap_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_trineSourceMap_local_bound

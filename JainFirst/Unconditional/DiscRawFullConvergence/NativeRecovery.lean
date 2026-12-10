module

public import JainFirst.Unconditional.DiscFiniteEnergy.Consumer
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroStrip
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Native.SliceStationaryStrips
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripCore

/-!
# Native strips of the original raw disc recoveries

Every constructor retains the supplied measured section's literal map of the
original state. The full boundary follows from its physical trace and continuous
compactification. Finite energy comes from the original-W consumer. No corrected
map, state, scale, node or geometric datum is selected again.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRawFullConvergence

open Floer Floer.V4 NativeInterface.V2 DiscNonlinear DiscFiniteEnergy
open OrdinaryStage SelectedWeight NativeDiscFacePreglue JainFirst.Analysis DiscNonlinear.TrineFace
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Measured

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M}
  {centre : C(ChordInterval × ChordInterval, M)} {δ : ℝ}
  {side : Bool} {node ε : ℝ}

/-- The original physical trace extends to the whole compactified boundary. -/
theorem measuredMap_boundary
    (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)
    (hL₀ : IsClosed L₀) (hL₁ : IsClosed L₁)
    (b : FaceConformalW1p side node ε δ Q.native.chart.planes)
    (hb : b ∈ Q.region) (edge : Bool) (r : ChordInterval) :
    Q.map b (r, if edge then chordFinish else chordStart) ∈
      (if edge then L₁ else L₀) := by
  have hTrace (s : ℝ) :
      stripMap (Q.map b) (s, if edge then 1 else 0) ∈
        (if edge then L₁ else L₀) := by
    have ht := Q.map_original_boundary hb edge s
    cases edge
    · simpa only [Bool.false_eq_true, ite_false, Q.native.realized.1] using ht
    · simpa only [ite_true, Q.native.realized.2.1] using ht
  let K : Set ChordInterval := {p | Q.map b
    (p, if edge then chordFinish else chordStart) ∈ (if edge then L₁ else L₀)}
  have hclosed : IsClosed (if edge then L₁ else L₀) := by
    cases edge
    · exact hL₀
    · exact hL₁
  have hK : IsClosed K := hclosed.preimage
    ((Q.map b).continuous.comp (continuous_id.prodMk continuous_const))
  have hRange : range stripParameter ⊆ K := by
    rintro _ ⟨s, rfl⟩
    change Q.map b (stripParameter s, if edge then chordFinish else chordStart) ∈
      (if edge then L₁ else L₀)
    have ht := hTrace s
    cases edge <;> simpa [stripMap, chordParameter] using ht
  exact closure_minimal hRange hK (Native.Slice.Block.denseRange_stripParameter r)

/-- A native strip with exactly the measured map and its physical properties. -/
def measuredStrip
    (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)
    (hL₀ : IsClosed L₀) (hL₁ : IsClosed L₁)
    (b : FaceConformalW1p side node ε δ Q.native.chart.planes)
    (hb : b ∈ Q.region)
    (hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (stripMap (Q.map b)) Floer.closedStrip)
    (hEq : ∀ z ∈ Floer.openStrip, stripResidual A (Q.map b) z = 0)
    (hEnergy : IntegrableOn (stripDensity A (Q.map b)) Floer.openStrip) :
    Strip A x x where
  map := Q.map b
  atOutput t := (Q.map_ends b t).1
  atInput t := (Q.map_ends b t).2
  atLower r := measuredMap_boundary Q hL₀ hL₁ b hb false r
  atUpper r := measuredMap_boundary Q hL₀ hL₁ b hb true r
  smooth := hsmooth
  equation := hEq
  finiteEnergy := hEnergy

end Measured

section OriginalFamilies

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

/-- Every ordinary face, including the empty stage: the same regional state
and physical solution give a native finite-energy strip. -/
def ordinaryRecoveredStrip (W : RetainedJointOriginalDiscW P δ)
    (hw : StageWeight G φ P δ) (s : Finset E)
    (c : RetainedOrdinaryDiscCarrier P s) (node ε : ℝ) (hε : 0 < ε)
    (b : OrdinaryState W s c node ε hε)
    (hb : b ∈ (W.ordinaryMeasured s c node ε hε).region)
    (hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
      (stripMap ((W.ordinaryMeasured s c node ε hε).map b)) Floer.closedStrip)
    (hEq : ∀ z ∈ Floer.openStrip,
      stripResidual (P.data s) ((W.ordinaryMeasured s c node ε hε).map b) z = 0) :
    Strip (P.data s) c.1 c.1 :=
  measuredStrip (W.ordinaryMeasured s c node ε hε)
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some s)) b hb hsmooth hEq
    (ordinary_measured_finiteEnergy W hw s c node ε hε b hb hsmooth hEq)

/-- The local-S construction uses the regularity and finite energy already
proved for the same measured zero; it selects no new solution. -/
def trineRecoveredStrip (W : RetainedJointOriginalDiscW P δ)
    (hεL : 0 < εL) (hπ : εL < Real.pi)
    (c : RetainedOriginalTrineDiscCarrier F aL) (node ε : ℝ) (hε : 0 < ε)
    (b : TrineState W c.1 c.2.1 c.2.2 node ε hε)
    (hb : b ∈ (W.trineMeasured c.1 c.2.1 c.2.2 node ε hε).region)
    (hz : (W.trineMeasured c.1 c.2.1 c.2.2 node ε hε).equation b = 0) :
    Strip (F.data aL) c.1 c.1 := by
  obtain ⟨_, _, _, hsmooth, _, hEq, _, _⟩ :=
    W.actual_trine_measured_zero_regular c.1 c.2.1 c.2.2 node ε hε b hb hz
  exact measuredStrip (W.trineMeasured c.1 c.2.1 c.2.2 node ε hε)
    (NativeRetainedUnaryGeometry.Trine.label_closed false)
    (NativeRetainedUnaryGeometry.Trine.label_closed true) b hb hsmooth hEq
    (W.actual_trine_measured_zero_finite_energy hεL hπ c.1 c.2.1 c.2.2
      node ε hε b hb hz)

end OriginalFamilies

end JainFirst.Unconditional.DiscRawFullConvergence

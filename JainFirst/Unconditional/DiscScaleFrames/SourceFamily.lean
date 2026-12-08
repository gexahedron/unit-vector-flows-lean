module

public import JainFirst.Unconditional.DiscScaleFrames.SourceTransport
public import JainFirst.Unconditional.DiscScaleFrames.SourceDiagonal
import all Mathlib.Basic.Real.Basic

/-!
# Continuous actual measured source families and local inverse bounds

Both changing completed sources are retained as their original closed
subspaces of the three-slot L4 carrier.  Explicit norm-continuous ambient
operators restrict to the chosen measured source equivalences and their
inverses.  Local bounds follow from continuity of these operators, without
a uniform comparison at zero scale or an extra boundedness premise.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer NativeInterface.V2 DiscNonlinear DiscNonlinear.TrineFace
open Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Pt" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "αp" => Ioi (0 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "Jet" => E × E × E

section Ambient

variable {P : αp → Bool → ℝ → Submodule ℝ E} {a₀ : αp}
  (side : Bool) (node : ℝ) (G : ContinuousWeightedSourceGaugeFamily P a₀)

/-- Forward measured jet transport, on the full fixed ambient carrier. -/
def sourceFamilyForwardAmbient (a : G.neighborhood) :
    StripLp (E := Jet) 4 →L[ℝ] StripLp (E := Jet) 4 :=
  (sourceDiagonalAmbient side node a.val).comp
    ((G.forwardAmbient 4 a).comp (sourceDiagonalInverseAmbient side node a₀))

/-- Reverse measured jet transport, on the same full ambient carrier. -/
def sourceFamilyInverseAmbient (a : G.neighborhood) :
    StripLp (E := Jet) 4 →L[ℝ] StripLp (E := Jet) 4 :=
  (sourceDiagonalAmbient side node a₀).comp
    ((G.inverseAmbient 4 a).comp (sourceDiagonalInverseAmbient side node a.val))

omit [CompleteSpace E] in
theorem continuous_sourceFamilyAmbient :
    Continuous (sourceFamilyForwardAmbient side node G) ∧
      Continuous (sourceFamilyInverseAmbient side node G) := by
  have hD := continuous_sourceDiagonalAmbient (E := E) side node
  have hG := G.continuous_ambient 4
  constructor
  · exact (hD.1.comp continuous_subtype_val).clm_comp
      (hG.1.clm_comp continuous_const)
  · exact continuous_const.clm_comp
      (hG.2.clm_comp (hD.2.comp continuous_subtype_val))

end Ambient

section ActualRows

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M}
  {A : StripData form} {x : HamiltonianChord A L₀ L₁}
  {lower upper : BraneData I M} {centre : αp → C(Sq,M)}
  {δ node : ℝ} {side : Bool}
  (Q : ∀ a : αp, ConformalRetainedDiscSection A x lower upper (centre a) δ side node a.val)
  {a₀ : αp}
  (G : ContinuousWeightedSourceGaugeFamily (fun a ↦ (Q a).native.chart.planes) a₀)
  (hδ : 0 ≤ δ)

/-- One actual measured source equivalence for every parameter in the
retained native gauge neighbourhood. -/
def sourceFamilyMap (a : G.neighborhood) :
    FaceConformalW1p side node a₀.val δ (Q a₀).native.chart.planes ≃L[ℝ]
      FaceConformalW1p side node a.val.val δ (Q a.val).native.chart.planes :=
  sourceTransport (Q a₀) (Q a.val) (G.gauge a) hδ

theorem sourceFamilyMap_base :
    sourceFamilyMap Q G hδ ⟨a₀,G.base_mem⟩ =
      ContinuousLinearEquiv.refl ℝ
        (FaceConformalW1p side node a₀.val δ (Q a₀).native.chart.planes) :=
  sourceTransport_base (Q a₀) (G.gauge ⟨a₀,G.base_mem⟩) G.base_forward hδ

/-- Exact restriction to the original completed measured source. -/
theorem sourceFamilyMap_forwardAmbient (a : G.neighborhood) :
    (FaceConformalW1p side node a.val.val δ (Q a.val).native.chart.planes).subtypeL.comp
        (sourceFamilyMap Q G hδ a).toContinuousLinearMap =
      (sourceFamilyForwardAmbient side node G a).comp
        (FaceConformalW1p side node a₀.val δ (Q a₀).native.chart.planes).subtypeL := by
  ext1 v
  let u := (Q a₀).sourceEquiv.symm v
  have hg : ((G.gauge a).sourceEquiv δ hδ 4 u).val = G.forwardAmbient 4 a u.val :=
    DFunLike.congr_fun (G.sourceEquiv_forwardAmbient a δ hδ 4) u
  change sourceDiagonalAmbient side node a.val
      (((G.gauge a).sourceEquiv δ hδ 4 u).val) =
    sourceDiagonalAmbient side node a.val
      (G.forwardAmbient 4 a (sourceDiagonalInverseAmbient side node a₀ v.val))
  rw [hg]
  rfl

/-- Exact restriction of the inverse to the same measured source. -/
theorem sourceFamilyMap_inverseAmbient (a : G.neighborhood) :
    (FaceConformalW1p side node a₀.val δ (Q a₀).native.chart.planes).subtypeL.comp
        (sourceFamilyMap Q G hδ a).symm.toContinuousLinearMap =
      (sourceFamilyInverseAmbient side node G a).comp
        (FaceConformalW1p side node a.val.val δ (Q a.val).native.chart.planes).subtypeL := by
  ext1 v
  let u := (Q a.val).sourceEquiv.symm v
  have hg : (((G.gauge a).sourceEquiv δ hδ 4).symm u).val = G.inverseAmbient 4 a u.val :=
    DFunLike.congr_fun (G.sourceEquiv_inverseAmbient a δ hδ 4) u
  change sourceDiagonalAmbient side node a₀
      ((((G.gauge a).sourceEquiv δ hδ 4).symm u).val) =
    sourceDiagonalAmbient side node a₀
      (G.inverseAmbient 4 a (sourceDiagonalInverseAmbient side node a.val v.val))
  rw [hg]
  rfl

/-- The actual maps are norm-continuous when read in their literal
common ambient jet carrier, from the fixed base source. -/
theorem continuous_sourceFamilyMap_reader :
    Continuous (fun a : G.neighborhood ↦
      (FaceConformalW1p side node a.val.val δ (Q a.val).native.chart.planes).subtypeL.comp
        (sourceFamilyMap Q G hδ a).toContinuousLinearMap) := by
  have h := (continuous_sourceFamilyAmbient side node G).1.clm_comp
    (continuous_const (y :=
      (FaceConformalW1p side node a₀.val δ (Q a₀).native.chart.planes).subtypeL))
  exact h.congr (fun a ↦ (sourceFamilyMap_forwardAmbient Q G hδ a).symm)

theorem norm_sourceFamilyMap_le_ambient (a : G.neighborhood) :
    ‖(sourceFamilyMap Q G hδ a).toContinuousLinearMap‖ ≤
      ‖sourceFamilyForwardAmbient side node G a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := DFunLike.congr_fun (sourceFamilyMap_forwardAmbient Q G hδ a) v
  change (sourceFamilyMap Q G hδ a v).val =
    sourceFamilyForwardAmbient side node G a v.val at h
  change ‖(sourceFamilyMap Q G hδ a v).val‖ ≤ _
  rw [h]
  exact (sourceFamilyForwardAmbient side node G a).le_opNorm v.val

theorem norm_sourceFamilyMap_inverse_le_ambient (a : G.neighborhood) :
    ‖(sourceFamilyMap Q G hδ a).symm.toContinuousLinearMap‖ ≤
      ‖sourceFamilyInverseAmbient side node G a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := DFunLike.congr_fun (sourceFamilyMap_inverseAmbient Q G hδ a) v
  change ((sourceFamilyMap Q G hδ a).symm v).val =
    sourceFamilyInverseAmbient side node G a v.val at h
  change ‖((sourceFamilyMap Q G hδ a).symm v).val‖ ≤ _
  rw [h]
  exact (sourceFamilyInverseAmbient side node G a).le_opNorm v.val

/-- One positive bound on a genuine open neighbourhood controls the
chosen source maps and their inverses.  No map is selected again. -/
theorem exists_sourceFamilyMap_local_bound :
    ∃ B > (0:ℝ), ∃ U : Set G.neighborhood,
      IsOpen U ∧ (⟨a₀,G.base_mem⟩ : G.neighborhood) ∈ U ∧
      ∀ a ∈ U,
        ‖(sourceFamilyMap Q G hδ a).toContinuousLinearMap‖ ≤ B ∧
        ‖(sourceFamilyMap Q G hδ a).symm.toContinuousLinearMap‖ ≤ B := by
  let aBase : G.neighborhood := ⟨a₀,G.base_mem⟩
  let F := sourceFamilyForwardAmbient side node G
  let H := sourceFamilyInverseAmbient side node G
  let B := ‖F aBase‖+‖H aBase‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  let U := {a : G.neighborhood | ‖F a‖ < B ∧ ‖H a‖ < B}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_sourceFamilyAmbient side node G).1.norm continuous_const).inter
      (isOpen_lt (continuous_sourceFamilyAmbient side node G).2.norm continuous_const)
  have hBase : aBase ∈ U := by
    constructor <;> dsimp only [B] <;> linarith [norm_nonneg (F aBase),norm_nonneg (H aBase)]
  refine ⟨B,hB,U,hU,hBase,fun a ha ↦ ?_⟩
  exact ⟨(norm_sourceFamilyMap_le_ambient Q G hδ a).trans ha.1.le,
    (norm_sourceFamilyMap_inverse_le_ambient Q G hδ a).trans ha.2.le⟩

end ActualRows
end JainFirst.Unconditional.DiscScaleFrames

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.continuous_sourceFamilyAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.continuous_sourceFamilyAmbient

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.sourceFamilyMap_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.sourceFamilyMap_base

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.sourceFamilyMap_forwardAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.sourceFamilyMap_forwardAmbient

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.sourceFamilyMap_inverseAmbient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.sourceFamilyMap_inverseAmbient

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.continuous_sourceFamilyMap_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.continuous_sourceFamilyMap_reader

/-- info: 'JainFirst.Unconditional.DiscScaleFrames.exists_sourceFamilyMap_local_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscScaleFrames.exists_sourceFamilyMap_local_bound

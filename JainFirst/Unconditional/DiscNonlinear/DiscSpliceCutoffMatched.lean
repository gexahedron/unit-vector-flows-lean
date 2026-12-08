module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffOperator
public import JainFirst.Native.GluingNodalMatching
import Mathlib.Tactic.Abel

/-! Exact error accounting on the node-matching kernel in
`eventually_exists_uniform_rightInverse_of_nodal_splice`. The two
retained component lifts are not identified with the glued operator:
their genuine comparison errors stay visible. The row and measured
norm are exactly those already chosen; scale-dependent analytic
comparison or decay is not a consequence of this decomposition. -/

@[expose] public noncomputable section

open Set MeasureTheory TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer NativeInterface.V2 TrineFace JainFirst.Native.Gluing

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval

/-- Only one scalar field and its actual bounded first jet. This datum
does not choose any section source, frame, or measure. -/
structure DiscSpliceScalarCut where
  cutoff : Point → ℝ
  smooth : ContDiff ℝ ∞ cutoff
  jetBound : ℝ
  bound : ∀ z ∈ Floer.openStrip, ‖cutoff z‖ + ‖fderiv ℝ cutoff z‖ ≤ jetBound

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "Y" => Lp E 4 (faceConformalMeasure side node ε)

abbrev discSpliceSourceCut (c : DiscSpliceScalarCut) : X →L[ℝ] X :=
  Q.measuredCutoffSource c.cutoff c.smooth c.bound

abbrev discSpliceTargetCut (c : DiscSpliceScalarCut) : Y →L[ℝ] Y :=
  Q.measuredCutoffTarget c.cutoff c.smooth (discCutoff_value_le_of_sum c.bound)

abbrev discSpliceCutCommutator (c : DiscSpliceScalarCut) : X →L[ℝ] Y :=
  Q.measuredCutoffCommutator c.cutoff c.smooth c.bound

variable {E₀ E₁ F₀ F₁ N : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ev₀ : E₀ →L[ℝ] N) (ev₁ : E₁ →L[ℝ] N)

local notation "K" => (nodeDifference ev₀ ev₁).ker

def discSpliceMatchedFst : K →L[ℝ] E₀ :=
  (ContinuousLinearMap.fst ℝ E₀ E₁).comp (Submodule.subtypeL K)

def discSpliceMatchedSnd : K →L[ℝ] E₁ :=
  (ContinuousLinearMap.snd ℝ E₀ E₁).comp (Submodule.subtypeL K)

theorem norm_discSpliceMatchedFst_le_one : ‖discSpliceMatchedFst ev₀ ev₁‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v.val.1‖ ≤ 1 * ‖v.val‖
  rw [one_mul]
  exact norm_fst_le _

theorem norm_discSpliceMatchedSnd_le_one : ‖discSpliceMatchedSnd ev₀ ev₁‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖v.val.2‖ ≤ 1 * ‖v.val‖
  rw [one_mul]
  exact norm_snd_le _

/-- Patch formed from the two specified actual component source lifts. -/
def discSpliceMeasuredPatch (c₀ c₁ : DiscSpliceScalarCut)
    (U₀ : E₀ →L[ℝ] X) (U₁ : E₁ →L[ℝ] X) : K →L[ℝ] X :=
  (Q.discSpliceSourceCut c₀).comp (U₀.comp (discSpliceMatchedFst ev₀ ev₁)) +
    (Q.discSpliceSourceCut c₁).comp (U₁.comp (discSpliceMatchedSnd ev₀ ev₁))

/-- Merge using the two specified target lifts in the same physical L⁴ row. -/
def discSpliceMeasuredMerge (c₀ c₁ : DiscSpliceScalarCut)
    (R₀ : F₀ →L[ℝ] Y) (R₁ : F₁ →L[ℝ] Y) : (F₀ × F₁) →L[ℝ] Y :=
  (Q.discSpliceTargetCut c₀).comp (R₀.comp (ContinuousLinearMap.fst ℝ F₀ F₁)) +
    (Q.discSpliceTargetCut c₁).comp (R₁.comp (ContinuousLinearMap.snd ℝ F₀ F₁))

theorem discSpliceMeasured_error_eq (D₀ : E₀ →L[ℝ] F₀) (D₁ : E₁ →L[ℝ] F₁)
    (c₀ c₁ : DiscSpliceScalarCut) (U₀ : E₀ →L[ℝ] X) (U₁ : E₁ →L[ℝ] X)
    (R₀ : F₀ →L[ℝ] Y) (R₁ : F₁ →L[ℝ] Y) :
    Q.derivative.comp (Q.discSpliceMeasuredPatch ev₀ ev₁ c₀ c₁ U₀ U₁) -
      (Q.discSpliceMeasuredMerge c₀ c₁ R₀ R₁).comp ((D₀.prodMap D₁).domRestrict K) =
    (Q.discSpliceCutCommutator c₀).comp (U₀.comp (discSpliceMatchedFst ev₀ ev₁)) +
    (Q.discSpliceCutCommutator c₁).comp (U₁.comp (discSpliceMatchedSnd ev₀ ev₁)) +
    (Q.discSpliceTargetCut c₀).comp
      ((Q.derivative.comp U₀ - R₀.comp D₀).comp (discSpliceMatchedFst ev₀ ev₁)) +
    (Q.discSpliceTargetCut c₁).comp
      ((Q.derivative.comp U₁ - R₁.comp D₁).comp (discSpliceMatchedSnd ev₀ ev₁)) := by
  apply ContinuousLinearMap.ext
  intro k
  have hBroken : ((D₀.prodMap D₁).domRestrict K) k = (D₀ k.val.1,D₁ k.val.2) := rfl
  simp only [discSpliceMeasuredPatch,discSpliceMeasuredMerge,discSpliceMatchedFst,
    discSpliceMatchedSnd,discSpliceCutCommutator,measuredCutoffCommutator,
    discSpliceSourceCut,discSpliceTargetCut,ContinuousLinearMap.comp_apply,
    add_apply,sub_apply,
    ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',hBroken,
    Submodule.subtypeL_apply,map_add,map_sub]
  abel

private theorem three_comp_norm_le {A₁ A₂ A₃ A₄ : Type}
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁]
    [NormedAddCommGroup A₂] [NormedSpace ℝ A₂]
    [NormedAddCommGroup A₃] [NormedSpace ℝ A₃]
    [NormedAddCommGroup A₄] [NormedSpace ℝ A₄]
    (f : A₃ →L[ℝ] A₄) (g : A₂ →L[ℝ] A₃) (p : A₁ →L[ℝ] A₂) (hp : ‖p‖ ≤ 1) :
    ‖f.comp (g.comp p)‖ ≤ ‖f‖ * ‖g‖ :=
  (f.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((g.opNorm_comp_le p).trans (mul_le_of_le_one_right (norm_nonneg _) hp)) (norm_nonneg _))

/-- The actual error expression takes only the two cutoff-commutator
bounds and the two genuine component-to-row operator comparisons.
The latter are not replaced by an assumption that there is no error. -/
theorem norm_discSpliceMeasured_error_le (D₀ : E₀ →L[ℝ] F₀) (D₁ : E₁ →L[ℝ] F₁)
    (c₀ c₁ : DiscSpliceScalarCut) (U₀ : E₀ →L[ℝ] X) (U₁ : E₁ →L[ℝ] X)
    (R₀ : F₀ →L[ℝ] Y) (R₁ : F₁ →L[ℝ] Y) :
    ‖Q.derivative.comp (Q.discSpliceMeasuredPatch ev₀ ev₁ c₀ c₁ U₀ U₁) -
      (Q.discSpliceMeasuredMerge c₀ c₁ R₀ R₁).comp ((D₀.prodMap D₁).domRestrict K)‖ ≤
      ‖Q.discSpliceCutCommutator c₀‖ * ‖U₀‖ +
      ‖Q.discSpliceCutCommutator c₁‖ * ‖U₁‖ +
      ‖Q.discSpliceTargetCut c₀‖ * ‖Q.derivative.comp U₀ - R₀.comp D₀‖ +
      ‖Q.discSpliceTargetCut c₁‖ * ‖Q.derivative.comp U₁ - R₁.comp D₁‖ := by
  rw [Q.discSpliceMeasured_error_eq ev₀ ev₁ D₀ D₁ c₀ c₁ U₀ U₁ R₀ R₁]
  have h₀ := norm_discSpliceMatchedFst_le_one ev₀ ev₁
  have h₁ := norm_discSpliceMatchedSnd_le_one ev₀ ev₁
  let t₀ : K →L[ℝ] Y :=
    (Q.discSpliceCutCommutator c₀).comp (U₀.comp (discSpliceMatchedFst ev₀ ev₁))
  let t₁ : K →L[ℝ] Y :=
    (Q.discSpliceCutCommutator c₁).comp (U₁.comp (discSpliceMatchedSnd ev₀ ev₁))
  let t₂ : K →L[ℝ] Y :=
    (Q.discSpliceTargetCut c₀).comp
      ((Q.derivative.comp U₀ - R₀.comp D₀).comp (discSpliceMatchedFst ev₀ ev₁))
  let t₃ : K →L[ℝ] Y :=
    (Q.discSpliceTargetCut c₁).comp
      ((Q.derivative.comp U₁ - R₁.comp D₁).comp (discSpliceMatchedSnd ev₀ ev₁))
  change ‖t₀ + t₁ + t₂ + t₃‖ ≤ _
  have hsum : ‖t₀ + t₁ + t₂ + t₃‖ ≤ ‖t₀‖ + ‖t₁‖ + ‖t₂‖ + ‖t₃‖ :=
    (norm_add_le (t₀ + t₁ + t₂) t₃).trans
      (add_le_add ((norm_add_le (t₀ + t₁) t₂).trans
        (add_le_add (norm_add_le t₀ t₁) (le_rfl : ‖t₂‖ ≤ ‖t₂‖)))
        (le_rfl : ‖t₃‖ ≤ ‖t₃‖))
  exact hsum.trans (add_le_add (add_le_add (add_le_add
    (three_comp_norm_le (Q.discSpliceCutCommutator c₀) U₀ _ h₀)
    (three_comp_norm_le (Q.discSpliceCutCommutator c₁) U₁ _ h₁))
    (three_comp_norm_le (Q.discSpliceTargetCut c₀) (Q.derivative.comp U₀ - R₀.comp D₀) _ h₀))
    (three_comp_norm_le (Q.discSpliceTargetCut c₁) (Q.derivative.comp U₁ - R₁.comp D₁) _ h₁))

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSpliceMeasured_error_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSpliceMeasured_error_eq

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_discSpliceMeasured_error_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.norm_discSpliceMeasured_error_le

module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffMatched
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeInteriorGauge
import all JainFirst.Native.GluingNodalMatching
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! Fixed-scale finite-rank recovery on the original measured row.
The corrected patch has the true common nodal reading and exactly the
same exterior raw jets and two trace values. Its additional error is
displayed in the original measured target norm, with no smallness claim. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer NativeInterface.V2 TrineFace JainFirst.Native.Gluing
open JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff
  (exists_nativeMeasuredInteriorNodeGauge)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Sq" => ChordInterval × ChordInterval

variable {E H M E₀ E₁ F₀ F₁ N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ev₀ : E₀ →L[ℝ] N) (ev₁ : E₁ →L[ℝ] N)

local notation "B" => (nodeDifference ev₀ ev₁).ker
local notation "X₀" => StripW1p δ Q.native.chart.planes 4
local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes
local notation "Y" => Lp E 4 (faceConformalMeasure side node ε)

/-- The common node coordinates are a function of the matched state.
There is no additional independent finite coordinate. -/
def discSpliceMatchedCommon : B →L[ℝ] N :=
  ev₀.comp (discSpliceMatchedFst ev₀ ev₁)

theorem discSpliceMatchedCommon_eq_snd :
    discSpliceMatchedCommon ev₀ ev₁ = ev₁.comp (discSpliceMatchedSnd ev₀ ev₁) := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : nodeDifference ev₀ ev₁ v.val = 0 := v.property
  change ev₀ v.val.1 = ev₁ v.val.2
  change ev₀ v.val.1 - ev₁ v.val.2 = 0 at hv
  exact sub_eq_zero.mp hv

/-- The old splice's exact defect in reading the common node. -/
def discSpliceRecoveryDefect (P : B →L[ℝ] X) (r : X →L[ℝ] N) : B →L[ℝ] N :=
  discSpliceMatchedCommon ev₀ ev₁ - r.comp P

/-- Only the source splice changes. The old measured target and merge
are unchanged, and the correction factors through the nodal fibre. -/
def discSpliceFixedRecoveryPatch (P : B →L[ℝ] X) (K : N →L[ℝ] X) (r : X →L[ℝ] N) :
    B →L[ℝ] X :=
  P + K.comp (Q.discSpliceRecoveryDefect ev₀ ev₁ P r)

theorem discSpliceFixedRecoveryPatch_recovers
    (P : B →L[ℝ] X) (K : N →L[ℝ] X) (r : X →L[ℝ] N)
    (hrK : r.comp K = ContinuousLinearMap.id ℝ N) :
    r.comp (Q.discSpliceFixedRecoveryPatch ev₀ ev₁ P K r) =
      discSpliceMatchedCommon ev₀ ev₁ := by
  apply ContinuousLinearMap.ext
  intro v
  have hrKn (n : N) : r (K n) = n := DFunLike.congr_fun hrK n
  simp only [discSpliceFixedRecoveryPatch, ContinuousLinearMap.comp_apply, add_apply, map_add,
    hrKn, discSpliceRecoveryDefect, sub_apply]
  abel

private theorem discSplice_readValue_add (u v : X) (z : Point) :
    Q.readValue (u + v) z = Q.readValue u z + Q.readValue v z := by
  change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (u + v)) z =
    Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm u) z +
    Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm v) z
  rw [map_add, map_add, add_apply]

/-- A fixed-scale support/readback result using the actual gauge.
It does not identify the old patch and the corrected patch in the neck. -/
theorem discSpliceFixedRecoveryPatch_preserves
    (P : B →L[ℝ] X) (K : N →L[ℝ] X) (r : X →L[ℝ] N)
    {U : Set Point} {p : Point} (b : ContDiffBump p) (J : N →L[ℝ] E)
    (hbU : closedBall p b.rOut ⊆ U)
    (hKval : ∀ n z, z ∈ Floer.closedStrip → Q.readValue (K n) z = b z • J n)
    (hKside : ∀ n s, Q.readValue (K n) (s,0) = 0 ∧ Q.readValue (K n) (s,1) = 0)
    (hKjet : ∀ n, ((Q.sourceEquiv.symm (K n)).val : Point → E × E × E) =ᵐ[μ]
      stripJet δ (fun w : Point ↦ b w • J n))
    (hKout : ∀ n z, z ∉ U → stripJet δ (fun w : Point ↦ b w • J n) z = 0) :
    let P' := Q.discSpliceFixedRecoveryPatch ev₀ ev₁ P K r
    (∀ v z, z ∈ Floer.closedStrip → z ∉ U → Q.readValue (P' v) z = Q.readValue (P v) z) ∧
    (∀ v s, Q.readValue (P' v) (s,0) = Q.readValue (P v) (s,0) ∧
      Q.readValue (P' v) (s,1) = Q.readValue (P v) (s,1)) ∧
    ∀ v, ∀ᵐ z ∂μ, z ∉ U →
      ((Q.sourceEquiv.symm (P' v)).val : Point → E × E × E) z =
      ((Q.sourceEquiv.symm (P v)).val : Point → E × E × E) z := by
  let Δ := Q.discSpliceRecoveryDefect ev₀ ev₁ P r
  let P' := Q.discSpliceFixedRecoveryPatch ev₀ ev₁ P K r
  have hP (v : B) : P' v = P v + K (Δ v) := rfl
  refine ⟨?_,?_,?_⟩
  · intro v z hzc hz
    have hzB : z ∉ tsupport (b : Point → ℝ) := by
      rw [b.tsupport_eq]
      exact fun h ↦ hz (hbU h)
    have hbz : b z = 0 := image_eq_zero_of_notMem_tsupport hzB
    rw [hP, discSplice_readValue_add Q, hKval (Δ v) z hzc, hbz, zero_smul, add_zero]
  · intro v s
    obtain ⟨h₀,h₁⟩ := hKside (Δ v) s
    constructor
    · rw [hP, discSplice_readValue_add Q, h₀, add_zero]
    · rw [hP, discSplice_readValue_add Q, h₁, add_zero]
  · intro v
    let u₀ : X₀ := Q.sourceEquiv.symm (P v)
    let u₁ : X₀ := Q.sourceEquiv.symm (K (Δ v))
    have hraw : Q.sourceEquiv.symm (P' v) = u₀ + u₁ := by rw [hP, map_add]
    rw [hraw]
    filter_upwards [Lp.coeFn_add u₀.val u₁.val, hKjet (Δ v)] with z ha hk hz
    change ((u₀.val + u₁.val : Lp (E × E × E) 4 μ) : Point → E × E × E) z =
      (u₀.val : Point → E × E × E) z
    rw [ha, Pi.add_apply, hk, hKout (Δ v) z hz, add_zero]

/-- The new term is exactly the actual native measured derivative of the
finite correction. It is not part of the unchanged target merge. -/
theorem discSpliceFixedRecoveryPatch_error_eq
    (P : B →L[ℝ] X) (K : N →L[ℝ] X) (r : X →L[ℝ] N)
    (T : (F₀ × F₁) →L[ℝ] Y) (D : B →L[ℝ] (F₀ × F₁)) :
    Q.derivative.comp (Q.discSpliceFixedRecoveryPatch ev₀ ev₁ P K r) - T.comp D =
      (Q.derivative.comp P - T.comp D) +
      (Q.derivative.comp K).comp (Q.discSpliceRecoveryDefect ev₀ ev₁ P r) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [discSpliceFixedRecoveryPatch, ContinuousLinearMap.comp_apply, add_apply, sub_apply,
    map_add]
  abel

theorem discSpliceFixedRecoveryPatch_error_finiteRank [FiniteDimensional ℝ N]
    (P : B →L[ℝ] X) (K : N →L[ℝ] X) (r : X →L[ℝ] N) :
    ∃ S : Submodule ℝ Y, FiniteDimensional ℝ S ∧
      LinearMap.range ((Q.derivative.comp K).comp
        (Q.discSpliceRecoveryDefect ev₀ ev₁ P r)).toLinearMap ≤ S := by
  refine ⟨LinearMap.range (Q.derivative.comp K).toLinearMap, inferInstance, ?_⟩
  rintro y ⟨v,rfl⟩
  exact ⟨(Q.discSpliceRecoveryDefect ev₀ ev₁ P r) v,rfl⟩

/-- The finite-rank term needs its own estimate in the old measured
operator norm. No smallness is inferred from rank or from support. -/
theorem norm_discSpliceFixedRecoveryPatch_error_le
    (P : B →L[ℝ] X) (K : N →L[ℝ] X) (r : X →L[ℝ] N)
    (T : (F₀ × F₁) →L[ℝ] Y) (D : B →L[ℝ] (F₀ × F₁)) (η : ℝ)
    (hExtra : ‖(Q.derivative.comp K).comp (Q.discSpliceRecoveryDefect ev₀ ev₁ P r)‖ ≤ η) :
    ‖Q.derivative.comp (Q.discSpliceFixedRecoveryPatch ev₀ ev₁ P K r) - T.comp D‖ ≤
      ‖Q.derivative.comp P - T.comp D‖ + η := by
  rw [Q.discSpliceFixedRecoveryPatch_error_eq ev₀ ev₁ P K r T D]
  let oldError : B →L[ℝ] Y := Q.derivative.comp P - T.comp D
  let extraError : B →L[ℝ] Y :=
    (Q.derivative.comp K).comp (Q.discSpliceRecoveryDefect ev₀ ev₁ P r)
  change ‖oldError + extraError‖ ≤ ‖oldError‖ + η
  have hExtra' : ‖extraError‖ ≤ η := hExtra
  calc
    ‖oldError + extraError‖ ≤ ‖oldError‖ + ‖extraError‖ := norm_add_le oldError extraError
    _ ≤ ‖oldError‖ + η := add_le_add (le_refl ‖oldError‖) hExtra'

/-- Apply the strict interior gauge to the precise old two-cutoff patch.
The merge, broken linearization, measured row, and both node evaluations
are never replaced. The extra norm is explicit and must be bounded in a
separate analytic argument. -/
theorem exists_discSpliceMeasuredMatchedRecoveryPatch
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ N]
    (J : N →L[ℝ] E) (hJ : Injective J)
    (U : Set Point) (hU : IsOpen U) (hUI : U ⊆ Floer.openStrip)
    (p : Point) (hp : p ∈ U)
    (D₀ : E₀ →L[ℝ] F₀) (D₁ : E₁ →L[ℝ] F₁)
    (c₀ c₁ : DiscSpliceScalarCut) (U₀ : E₀ →L[ℝ] X) (U₁ : E₁ →L[ℝ] X)
    (R₀ : F₀ →L[ℝ] Y) (R₁ : F₁ →L[ℝ] Y) :
    let P := Q.discSpliceMeasuredPatch ev₀ ev₁ c₀ c₁ U₀ U₁
    let T := Q.discSpliceMeasuredMerge c₀ c₁ R₀ R₁
    let D := (D₀.prodMap D₁).domRestrict B
    ∃ (l : E →L[ℝ] N) (K : N →L[ℝ] X) (r : X →L[ℝ] N)
      (P' : B →L[ℝ] X) (Δ : B →L[ℝ] N),
      LeftInverse l J ∧ (∀ u, r u = l (Q.readValue u p)) ∧
      r.comp K = ContinuousLinearMap.id ℝ N ∧
      Δ = discSpliceMatchedCommon ev₀ ev₁ - r.comp P ∧ P' = P + K.comp Δ ∧
      r.comp P' = discSpliceMatchedCommon ev₀ ev₁ ∧
      (∀ v z, z ∈ Floer.closedStrip → z ∉ U → Q.readValue (P' v) z = Q.readValue (P v) z) ∧
      (∀ v s, Q.readValue (P' v) (s,0) = Q.readValue (P v) (s,0) ∧
        Q.readValue (P' v) (s,1) = Q.readValue (P v) (s,1)) ∧
      (∀ v, ∀ᵐ z ∂μ, z ∉ U →
        ((Q.sourceEquiv.symm (P' v)).val : Point → E × E × E) z =
        ((Q.sourceEquiv.symm (P v)).val : Point → E × E × E) z) ∧
      Q.derivative.comp P' - T.comp D =
        (Q.derivative.comp P - T.comp D) + (Q.derivative.comp K).comp Δ ∧
      (∃ S : Submodule ℝ Y, FiniteDimensional ℝ S ∧
        LinearMap.range ((Q.derivative.comp K).comp Δ).toLinearMap ≤ S) ∧
      ∀ η : ℝ, ‖(Q.derivative.comp K).comp Δ‖ ≤ η →
        ‖Q.derivative.comp P' - T.comp D‖ ≤ ‖Q.derivative.comp P - T.comp D‖ + η := by
  obtain ⟨b,l,K,r,hbU,hl,hr,hrK,hKval,hKside,hKjet,hKout⟩ :=
    exists_nativeMeasuredInteriorNodeGauge Q J hJ U hU hUI p hp
  let P := Q.discSpliceMeasuredPatch ev₀ ev₁ c₀ c₁ U₀ U₁
  let T := Q.discSpliceMeasuredMerge c₀ c₁ R₀ R₁
  let D := (D₀.prodMap D₁).domRestrict B
  let Δ := Q.discSpliceRecoveryDefect ev₀ ev₁ P r
  let P' := Q.discSpliceFixedRecoveryPatch ev₀ ev₁ P K r
  obtain ⟨hOut,hSide,hRaw⟩ :=
    Q.discSpliceFixedRecoveryPatch_preserves ev₀ ev₁ P K r b J hbU hKval hKside hKjet hKout
  exact ⟨l,K,r,P',Δ,hl,hr,hrK,rfl,rfl,
    Q.discSpliceFixedRecoveryPatch_recovers ev₀ ev₁ P K r hrK,hOut,hSide,hRaw,
    Q.discSpliceFixedRecoveryPatch_error_eq ev₀ ev₁ P K r T D,
    Q.discSpliceFixedRecoveryPatch_error_finiteRank ev₀ ev₁ P K r,
    Q.norm_discSpliceFixedRecoveryPatch_error_le ev₀ ev₁ P K r T D⟩

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.exists_discSpliceMeasuredMatchedRecoveryPatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.exists_discSpliceMeasuredMatchedRecoveryPatch

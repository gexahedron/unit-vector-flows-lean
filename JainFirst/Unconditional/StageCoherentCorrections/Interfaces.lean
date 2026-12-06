module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesAllStages
public import JainFirst.Unconditional.StageGluing.Recovery.General

/-!
# The coherent ordinary-stage correction family: statements

Blueprint action `strip-gluing--stage-coherent-corrections`.

All objects are those of the proved actions:

* `S : AllStageTwistedSourceThreshold G φ hw` — the common ray, the twists `Θ_R` and the weighted source gauges
  `g♯_{a,R}` of `gluing-smoothness--proper-stage-spliced-source-identifications`
  (`NativeOrdinaryTwistedSpliceSourceAssembly.lean`);
* `C : AllStagePhysicalPhaseSlices G φ hw S` — the two-phase slices of `gluing-uniqueness--stage-phase-slices`
  (`NativeOrdinaryPhysicalPhaseSlicesAllStages.lean`); `S` and `C` exist only as `Nonempty`, so they are parameters
  of the family;
* `StageCorrectionFamily P hw` (`StageGluing/Recovery/General.lean`) — the general correction family on the complete
  carrier over the literal retained frames `retainedFrames G φ hw b.left.val b.right.val`, whose recovery theorems
  apply to every instance.

`carry S b a R = Θ_R ∘ g♯_{a,R}` maps the fixed twisted source `W^{1,4}_δ(Θ_a⁻¹P_a)` at the base neck `a` onto the
literal weight-`δ` source at `R`. `StageCoherentCorrectionFamily S C` records the action: a general correction family
whose right inverses have range the two-phase slice, and whose zeros carried back to the fixed twisted source of any
base neck `a ≥ N` depend continuously on `R` in the gauge neighbourhood of `a`.

Derived here: the inverse maps into the slice, the zero lies in the slice, the centre derivative is injective on the
slice, so the right inverse with range in the slice is unique; readers for every clause of `IsCorrection`; `later`
(restriction of the same inverses and zeros to a later threshold).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
  JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.Correction (IsCorrection)
open JainFirst.Unconditional.StageGluing.Recovery (StageCorrectionFamily)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}

local notation "B" => AllStageBrokenConfigurations G φ P
local notation "W" b:max => allStageRetainedFrames G φ hw b
local notation "Y" => StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4

/-! ## The carried coordinates -/

section Carry

variable (S : AllStageTwistedSourceThreshold G φ hw)

local notation "ray" b:max R:max => neckRayInclusion G φ (W b) (S.start_mem b) R

/-- `Θ_R ∘ g♯_{a,R}`: the fixed twisted source at the base neck `a` onto the literal source at `R`. -/
def carry (b : B) (a : Ici S.start) (R : (S.weightedGauge b a).neighborhood) :
    StripW1p δ (twistedPlanes (W b) (ray b a)) 4 ≃L[ℝ]
      StripW1p δ (literalPlanes (W b) (ray b R.val)) 4 :=
  (((S.weightedGauge b a).gauge R).sourceEquiv δ hw.1.le 4).trans
    (literalSourceTwist (W b) (ray b R.val))

/-- The carried point is the published literal source identification `Θ_R g♯_{a,R} Θ_a⁻¹` applied after `Θ_a`. -/
theorem carry_apply (b : B) (a : Ici S.start) (R : (S.weightedGauge b a).neighborhood)
    (x : StripW1p δ (twistedPlanes (W b) (ray b a)) 4) :
    carry S b a R x = S.sourceIdentification b a R (literalSourceTwist (W b) (ray b a) x) := by
  simp only [carry, AllStageTwistedSourceThreshold.sourceIdentification, restrictedLiteralSourceGauge,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem carry_symm_apply (b : B) (a : Ici S.start) (R : (S.weightedGauge b a).neighborhood)
    (y : StripW1p δ (literalPlanes (W b) (ray b R.val)) 4) :
    (carry S b a R).symm y =
      (((S.weightedGauge b a).gauge R).sourceEquiv δ hw.1.le 4).symm
        ((literalSourceTwist (W b) (ray b R.val)).symm y) := rfl

/-- The twist preserves the weighted norm: the norm of the carried point is that of the gauge image. -/
theorem norm_carry (b : B) (a : Ici S.start) (R : (S.weightedGauge b a).neighborhood)
    (x : StripW1p δ (twistedPlanes (W b) (ray b a)) 4) :
    ‖carry S b a R x‖ = ‖((S.weightedGauge b a).gauge R).sourceEquiv δ hw.1.le 4 x‖ :=
  norm_literalSourceTwist (W b) (ray b R.val) _

end Carry

/-! ## A later threshold of a general family -/

/-- The same inverses and zeros of a general family, restricted to the necks `R ≥ N` of a later threshold `N`. -/
def laterFamily (K : StageCorrectionFamily P hw) {N : ℝ} (hN : K.threshold ≤ N) : StageCorrectionFamily P hw where
  rate := K.rate
  rate_pos := K.rate_pos
  inverseBound := K.inverseBound
  inverseBound_pos := K.inverseBound_pos
  constant := K.constant
  constant_nonneg := K.constant_nonneg
  radius := K.radius
  radius_pos := K.radius_pos
  threshold := N
  frames_start_le := fun b ↦ (K.frames_start_le b).trans hN
  inverse := fun b R hR ↦ K.inverse b R (hN.trans hR)
  correction := fun b R hR ↦ K.correction b R (hN.trans hR)
  isCorrection := fun b R hR ↦ K.isCorrection b R (hN.trans hR)

theorem laterFamily_inverse (K : StageCorrectionFamily P hw) {N : ℝ} (hN : K.threshold ≤ N) (b : B) (R : ℝ)
    (hR : N ≤ R) : (laterFamily K hN).inverse b R hR = K.inverse b R (hN.trans hR) := rfl

theorem laterFamily_correction (K : StageCorrectionFamily P hw) {N : ℝ} (hN : K.threshold ≤ N) (b : B) (R : ℝ)
    (hR : N ≤ R) : (laterFamily K hN).correction b R hR = K.correction b R (hN.trans hR) := rfl

/-! ## The coherent family -/

section Family

variable (S : AllStageTwistedSourceThreshold G φ hw) (C : AllStagePhysicalPhaseSlices G φ hw S)

/-- **The coherent correction family `C` of `P`** (action `strip-gluing--stage-coherent-corrections`).

`family` is one general correction family on the complete carrier (rate `κ > 0`, bound `M > 0`, constant `C₀ ≥ 0`,
radius `r > 0`, threshold `N` past the start of every retained framed family, and for every member `b` and `R ≥ N`
a right inverse `Q_{b,R}` and a zero `x_{b,R}` with `IsCorrection`: the closed ball of radius `r` lies in the
coordinate region, `D Q = id`, `‖Q‖ ≤ M`, `x` in the ball, the region and `Q.range`, `F(x) = 0`, `‖x‖ ≤ C₀e^{−κR}`,
and `x` is the only zero in the ball and `Q.range`). The threshold is past the start of the common ray of the twists
and gauges and past the neck of the slices; the range of `Q_{b,R}` is the two-phase slice at `R`; and for every
member and every base neck `a ≥ N` the carried zeros `(g♯_{a,R})⁻¹ Θ_R⁻¹ x_{b,R}` of the fixed twisted source at `a`
are continuous in `R` on the gauge neighbourhood of `a` (intersected with `R ≥ N`). -/
structure StageCoherentCorrectionFamily where
  family : StageCorrectionFamily P hw
  source_start_le : S.start ≤ family.threshold
  slice_neck_le : C.neck ≤ family.threshold
  inverse_range : ∀ (b : B) (R : ℝ) (hR : family.threshold ≤ R),
    (family.inverse b R hR).range = C.slice b ⟨R, source_start_le.trans hR⟩
  continuous_carried : ∀ (b : B) (a : Ici S.start), family.threshold ≤ a.val →
    Continuous (fun R : {R : (S.weightedGauge b a).neighborhood // family.threshold ≤ R.val.val} ↦
      (carry S b a R.1).symm (family.correction b R.1.val.val R.2))

namespace StageCoherentCorrectionFamily

variable {S C} (K : StageCoherentCorrectionFamily S C)

/-! ### Readers of the correction clause -/

theorem closedBall_subset_region (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    closedBall (0 : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4) K.family.radius ⊆
      (K.family.preglue b R hR).nativeChart.region :=
  (K.family.isCorrection b R hR).1

theorem derivative_comp_inverse (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    (fderiv ℝ (K.family.preglue b R hR).nativeChart.sectionMap 0).comp (K.family.inverse b R hR) =
      ContinuousLinearMap.id ℝ Y :=
  (K.family.isCorrection b R hR).2.1

theorem norm_inverse_le (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    ‖K.family.inverse b R hR‖ ≤ K.family.inverseBound :=
  (K.family.isCorrection b R hR).2.2.1

theorem correction_mem_closedBall (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    K.family.correction b R hR ∈
      closedBall (0 : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4) K.family.radius :=
  (K.family.isCorrection b R hR).2.2.2.1

theorem correction_mem_region (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    K.family.correction b R hR ∈ (K.family.preglue b R hR).nativeChart.region :=
  (K.family.isCorrection b R hR).2.2.2.2.1

theorem correction_mem_range (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    K.family.correction b R hR ∈ (K.family.inverse b R hR).range :=
  (K.family.isCorrection b R hR).2.2.2.2.2.1

theorem sectionMap_correction (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    (K.family.preglue b R hR).nativeChart.sectionMap (K.family.correction b R hR) = 0 :=
  (K.family.isCorrection b R hR).2.2.2.2.2.2.1

theorem norm_correction_le (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    ‖K.family.correction b R hR‖ ≤ K.family.constant * Real.exp (-(K.family.rate * R)) :=
  (K.family.isCorrection b R hR).2.2.2.2.2.2.2.1

theorem correction_unique (b : B) (R : ℝ) (hR : K.family.threshold ≤ R)
    (y : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4)
    (hy : y ∈ closedBall (0 : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4) K.family.radius)
    (hyQ : y ∈ (K.family.inverse b R hR).range)
    (hy0 : (K.family.preglue b R hR).nativeChart.sectionMap y = 0) :
    y = K.family.correction b R hR :=
  (K.family.isCorrection b R hR).2.2.2.2.2.2.2.2 y hy hyQ hy0

/-! ### The slice -/

/-- The right inverse maps into the two-phase slice. -/
theorem inverse_mem_slice (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) (y : Y) :
    K.family.inverse b R hR y ∈ C.slice b ⟨R, K.source_start_le.trans hR⟩ :=
  (K.inverse_range b R hR).le ⟨y, rfl⟩

/-- The zero lies in the two-phase slice. -/
theorem correction_mem_slice (b : B) (R : ℝ) (hR : K.family.threshold ≤ R) :
    K.family.correction b R hR ∈ C.slice b ⟨R, K.source_start_le.trans hR⟩ :=
  (K.inverse_range b R hR).le (K.correction_mem_range b R hR)

/-- The centre derivative is injective on the two-phase slice. -/
theorem derivative_injOn_slice (b : B) (R : ℝ) (hR : K.family.threshold ≤ R)
    (x y : StripW1p δ (literalPlanes (W b) (neckRayInclusion G φ (W b) (S.start_mem b)
      ⟨R, K.source_start_le.trans hR⟩)) 4)
    (hx : x ∈ C.slice b ⟨R, K.source_start_le.trans hR⟩)
    (hy : y ∈ C.slice b ⟨R, K.source_start_le.trans hR⟩)
    (hxy : fderiv ℝ (K.family.preglue b R hR).nativeChart.sectionMap 0 x =
      fderiv ℝ (K.family.preglue b R hR).nativeChart.sectionMap 0 y) :
    x = y := by
  have hx' : x ∈ (K.family.inverse b R hR).range := (K.inverse_range b R hR).symm.le hx
  have hy' : y ∈ (K.family.inverse b R hR).range := (K.inverse_range b R hR).symm.le hy
  obtain ⟨u, hu⟩ := hx'
  obtain ⟨v, hv⟩ := hy'
  have hDQ := K.derivative_comp_inverse b R hR
  have hu' : fderiv ℝ (K.family.preglue b R hR).nativeChart.sectionMap 0 (K.family.inverse b R hR u) = u :=
    DFunLike.congr_fun hDQ u
  have hv' : fderiv ℝ (K.family.preglue b R hR).nativeChart.sectionMap 0 (K.family.inverse b R hR v) = v :=
    DFunLike.congr_fun hDQ v
  have hxu : fderiv ℝ (K.family.preglue b R hR).nativeChart.sectionMap 0 x = u := by
    rw [← hu]; exact hu'
  have hyv : fderiv ℝ (K.family.preglue b R hR).nativeChart.sectionMap 0 y = v := by
    rw [← hv]; exact hv'
  have huv : u = v := hxu.symm.trans (hxy.trans hyv)
  rw [← hu, ← hv, huv]

/-- **Uniqueness of the slice inverse.** Every right inverse of the centre derivative with values in the two-phase
slice is the family's right inverse. -/
theorem inverse_unique (b : B) (R : ℝ) (hR : K.family.threshold ≤ R)
    (Q' : Y →L[ℝ] StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4)
    (hDQ' : (fderiv ℝ (K.family.preglue b R hR).nativeChart.sectionMap 0).comp Q' = ContinuousLinearMap.id ℝ Y)
    (hQ' : ∀ y, Q' y ∈ C.slice b ⟨R, K.source_start_le.trans hR⟩) :
    Q' = K.family.inverse b R hR := by
  apply ContinuousLinearMap.ext
  intro y
  apply K.derivative_injOn_slice b R hR _ _ (hQ' y) (K.inverse_mem_slice b R hR y)
  have h1 := DFunLike.congr_fun hDQ' y
  have h2 := DFunLike.congr_fun (K.derivative_comp_inverse b R hR) y
  exact h1.trans h2.symm

/-! ### A later threshold -/

theorem later_inverse_range {N' : ℝ} (hN : K.family.threshold ≤ N') (b : B) (R : ℝ) (hR : N' ≤ R) :
    ((laterFamily K.family hN).inverse b R hR).range =
      C.slice b ⟨R, (K.source_start_le.trans hN).trans hR⟩ :=
  K.inverse_range b R (hN.trans hR)

theorem continuous_carried_later {N' : ℝ} (hN : K.family.threshold ≤ N') (b : B) (a : Ici S.start)
    (ha : N' ≤ a.val) :
    Continuous (fun R : {R : (S.weightedGauge b a).neighborhood // N' ≤ R.val.val} ↦
      (carry S b a R.1).symm ((laterFamily K.family hN).correction b R.1.val.val R.2)) := by
  have hj : Continuous (fun R : {R : (S.weightedGauge b a).neighborhood // N' ≤ R.val.val} ↦
      (⟨R.1, hN.trans R.2⟩ : {R : (S.weightedGauge b a).neighborhood // K.family.threshold ≤ R.val.val})) :=
    continuous_subtype_val.subtype_mk _
  have h := (K.continuous_carried b a (hN.trans ha)).comp hj
  refine h.congr fun R ↦ ?_
  exact congrArg (carry S b a R.1).symm (laterFamily_correction K.family hN b R.1.val.val R.2).symm

/-- **Restriction to a later threshold**: the same inverses and zeros, restricted to `R ≥ N'`, form a coherent family
again (literally the same functions). -/
def later {N' : ℝ} (hN : K.family.threshold ≤ N') : StageCoherentCorrectionFamily S C where
  family := laterFamily K.family hN
  source_start_le := K.source_start_le.trans hN
  slice_neck_le := K.slice_neck_le.trans hN
  inverse_range := K.later_inverse_range hN
  continuous_carried := fun b a ha ↦ K.continuous_carried_later hN b a ha

theorem later_threshold {N' : ℝ} (hN : K.family.threshold ≤ N') : (K.later hN).family.threshold = N' := rfl

theorem later_inverse {N' : ℝ} (hN : K.family.threshold ≤ N') (b : B) (R : ℝ) (hR : N' ≤ R) :
    (K.later hN).family.inverse b R hR = K.family.inverse b R (hN.trans hR) := rfl

theorem later_correction {N' : ℝ} (hN : K.family.threshold ≤ N') (b : B) (R : ℝ) (hR : N' ≤ R) :
    (K.later hN).family.correction b R hR = K.family.correction b R (hN.trans hR) := rfl

end StageCoherentCorrectionFamily

end Family

end JainFirst.Unconditional.StageCoherentCorrections

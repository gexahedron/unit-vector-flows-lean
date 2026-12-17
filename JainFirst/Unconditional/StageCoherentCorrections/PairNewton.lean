module

public import JainFirst.Unconditional.StageCoherentCorrections.Interfaces
public import JainFirst.Unconditional.StageCoherentCorrections.EquationContinuity
public import JainFirst.Unconditional.StageGluing.Correction.Main
public import JainFirst.Unconditional.StageGluing.BaseCorrection.PairCorrection
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue

/-!
# Newton zeros in the two-phase slices, one member at a time

Step 4(i) of `strip-gluing--stage-coherent-corrections`.

* `MemberSliceInverse S C b`: the conclusion of `uniform-right-inverse--stage-phase-slice` at one member `b` of the
  carrier (a bound `M > 0`, a neck past the slices, and for every `R` past it a right inverse of the centre derivative
  of the retained restored equation with range the two-phase slice and norm at most `M`). It is the shape in which
  `AllStagePhaseSliceInverse` is read at one member in `Main.lean`; here it is a hypothesis, so that this module does
  not depend on the slice-inverse modules.
* `exists_member_error`: the error bound of `preglue-error--proper-stage` at one member, by cases on the stage
  (`correctionRate_spec` at `s ≠ ∅`, `baseCorrectionRate_spec` at `∅`).
* `CoherentMember S C b`: one pair correction family of the retained framed family of `b` whose right inverses are the
  slice inverses, together with the Newton constants (quadratic estimate, `4MKr ≤ 1`, strict size bound) and the
  uniform radii used by the continuity argument (a region radius `ρ > r` valid at every neck, the uniform cylinder
  radius `r_U` of `exists_uniformCylinder` and the uniform value bound `c` with `c r < r_U`).
* `nonempty_coherentMember`: such a member exists, from the slice inverse, `retainedFrames_remainderEstimate`,
  `exists_member_error`, `exists_uniformCylinder`, `exists_uniform_spatialStripTube_value_norm` and the Newton step
  `exists_zero_of_remainderEstimateAt`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Pairwise.OrdinaryStagePreglue
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageGluing.Frames JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
  JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
  JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Unconditional.StageGluing.Correction (IsCorrection correctionRate correctionRate_spec)
open JainFirst.Unconditional.StageGluing.Recovery (PairCorrectionFamily)
open JainFirst.Unconditional.StageGluing.BaseCorrection
  (AllStageBrokenConfigurations baseCorrectionRate baseCorrectionRate_spec)
open JainFirst.Unconditional.StageGluing.Nonlinear
  (QuadraticRemainderOn RemainderEstimateAt exists_zero_of_remainderEstimateAt)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}

local notation "B" => AllStageBrokenConfigurations G φ P
local notation "W" b:max => allStageRetainedFrames G φ hw b
local notation "Y" => StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4
local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "Jet" => RoundGraphSpatialJetFeatures E

/-! ## The error bound at one member -/

/-- **The preglue error at one member of the carrier** (`preglue-error--proper-stage`): a rate `κ > 0` and a constant
`K > 0` such that for all large `R` every restored preglue of the representatives of `b` at `R` has centre value of
norm at most `K e^{-κR}`. At `s ≠ ∅` this is `correctionRate_spec`, at `∅` `baseCorrectionRate_spec`; no regularity is
used. -/
theorem exists_member_error (hw : StageWeight G φ P δ) (b : B) :
    ∃ κ > (0 : ℝ), ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ Bp : RestoredPreglue G φ P b.left.val b.right.val R δ,
        ‖Bp.nativeChart.sectionMap 0‖ ≤ K * Real.exp (-(κ * R)) := by
  cases b with
  | inl b =>
    obtain ⟨hκ, hErr⟩ := correctionRate_spec hw b.1.property b.2.1 b.2.2.2.1 b.2.2.1
    obtain ⟨K, hK, hEv⟩ := hErr b.leftRepresentative.val b.rightRepresentative.val
    exact ⟨_, hκ, K, hK, hEv⟩
  | inr b =>
    obtain ⟨hκ, hErr⟩ := baseCorrectionRate_spec hw b.1 b.2.2.1 b.2.1
    obtain ⟨K, hK, hEv⟩ := hErr (Quotient.out b.2.2.2.1.val).val (Quotient.out b.2.2.2.2.val).val
    exact ⟨_, hκ, K, hK, hEv⟩

/-! ## The slice inverse at one member (hypothesis form) -/

section Member

variable (S : AllStageTwistedSourceThreshold G φ hw) (C : AllStagePhysicalPhaseSlices G φ hw S)

local notation "ray" b:max R:max => neckRayInclusion G φ (W b) (S.start_mem b) R

/-- The conclusion of `uniform-right-inverse--stage-phase-slice` read at one member `b`: a bound, a neck past the
slices, and for every `R` past it a right inverse of the actual centre derivative with range the two-phase slice. -/
structure MemberSliceInverse (b : B) where
  bound : ℝ
  bound_pos : 0 < bound
  neck : ℝ
  phase_neck : C.neck ≤ neck
  inverse : ∀ R : Ici S.start, neck ≤ R.val → (Y →L[ℝ] StripW1p δ (literalPlanes (W b) (ray b R)) 4)
  right_inverse : ∀ (R : Ici S.start) (h : neck ≤ R.val),
    (fderiv ℝ ((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.sectionMap 0).comp
      (inverse R h) = ContinuousLinearMap.id ℝ Y
  range_eq : ∀ (R : Ici S.start) (h : neck ≤ R.val), (inverse R h).range = C.slice b R
  norm_le : ∀ (R : Ici S.start) (h : neck ≤ R.val), ‖inverse R h‖ ≤ bound

/-- **One coherent member.** A pair correction family of the retained framed family of `b`, on a ray past the common
ray and the slices, whose right inverses have range the two-phase slices, with the Newton constants of its zeros and
the uniform radii used by the continuity argument. -/
structure CoherentMember (b : B) where
  pair : PairCorrectionFamily (W b)
  start_le : S.start ≤ pair.threshold
  slice_neck_le : C.neck ≤ pair.threshold
  inverse_range : ∀ (R : ℝ) (h : pair.threshold ≤ R),
    (pair.inverse R h).range = C.slice b ⟨R, start_le.trans h⟩
  newtonConstant : ℝ
  newtonConstant_nonneg : 0 ≤ newtonConstant
  small : 4 * pair.inverseBound * newtonConstant * pair.radius ≤ 1
  quadratic : ∀ (R : ℝ) (h : pair.threshold ≤ R),
    QuadraticRemainderOn (pair.preglue R h).nativeChart.sectionMap
      (fderiv ℝ (pair.preglue R h).nativeChart.sectionMap 0) pair.radius newtonConstant
  bound_lt : ∀ (R : ℝ) (_ : pair.threshold ≤ R), pair.constant * Real.exp (-(pair.rate * R)) < pair.radius
  regionRadius : ℝ
  radius_lt_region : pair.radius < regionRadius
  region : ∀ R : NeckRay (W b),
    closedBall (0 : StripW1p δ (literalPlanes (W b) R) 4) regionRadius ⊆
      ((W b).restored R.val R.property).nativeChart.region
  cylinderRadius : ℝ
  cylinderRadius_pos : 0 < cylinderRadius
  cylinder : ∀ a : NeckRay (W b), ∃ U : Set Jet, IsOpen U ∧
    fixedReferenceBackground φ (W b) a a ∈ boundedCompositionDomain U ∧
    U ×ˢ ball (0 : Fibre) cylinderRadius ⊆ fixedReferenceCoefficientDomain φ (W b) a
  valueBound : ℝ
  value_le : ∀ R : NeckRay (W b),
    ‖((W b).restored R.val R.property).coefficientSection.tube.fullBoundedValue‖ ≤ valueBound
  value_small : valueBound * pair.radius < cylinderRadius

/-- **Existence of a coherent member** from the slice inverse of the member, with the remainder estimate of the
retained frames, the member's error bound, the uniform cylinder and the uniform value bound. -/
theorem nonempty_coherentMember (b : B) (Mi : MemberSliceInverse S C b) : Nonempty (CoherentMember S C b) := by
  obtain ⟨ρ, hρ, K, hK, hEst⟩ := retainedFrames_remainderEstimate G φ hw b.left.val b.right.val
  obtain ⟨c, hc, hcT⟩ :=
    JainFirst.NativeInterface.V2.SpatialStripTube.exists_uniform_spatialStripTube_value_norm
      (E := Fibre) (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ hw.1.le
  obtain ⟨rU, hrU0, hCyl⟩ := exists_uniformCylinder φ (W b)
  obtain ⟨κ, hκ, Ke, hKe, hErr⟩ := exists_member_error hw b
  let M := Mi.bound
  have hM : 0 < M := Mi.bound_pos
  have hden : 0 < 4 * M * K + 1 := by positivity
  let r := min (ρ / 2) (min (rU / (2 * c)) (1 / (4 * M * K + 1)))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrρ2 : r ≤ ρ / 2 := min_le_left _ _
  have hrρ : r ≤ ρ := hrρ2.trans (by linarith)
  have hrρlt : r < ρ := lt_of_le_of_lt hrρ2 (by linarith)
  have hrU : c * r < rU := by
    have h1 : r ≤ rU / (2 * c) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : c * r ≤ c * (rU / (2 * c)) := mul_le_mul_of_nonneg_left h1 hc.le
    have h3 : c * (rU / (2 * c)) = rU / 2 := by field_simp
    linarith
  have hsmall : 4 * M * K * r ≤ 1 := by
    have h1 : r ≤ 1 / (4 * M * K + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 ≤ 4 * M * K := by positivity
    calc 4 * M * K * r ≤ 4 * M * K * (1 / (4 * M * K + 1)) := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ 1 := by
          rw [mul_one_div]
          exact (div_le_one hden).2 (by linarith)
  -- the size threshold
  have hTend : Tendsto (fun R : ℝ ↦ 2 * M * Ke * Real.exp (-(κ * R))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul (2 * M * Ke)
    simpa [Function.comp_def] using h
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 ((hTend.eventually (gt_mem_nhds (half_pos hr))).mono
    fun _ h ↦ h.le)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hErr
  let N := max (max T₁ T₂) Mi.neck
  have hNeck : Mi.neck ≤ N := le_max_right _ _
  have hSliceN : C.neck ≤ N := Mi.phase_neck.trans hNeck
  have hStartN : S.start ≤ N := C.source_neck.trans hSliceN
  have hFramesN : (W b).frames.start ≤ N := (S.start_mem b).trans hStartN
  have hT₁N : T₁ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hT₂N : T₂ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  -- the Newton step at every neck of the ray
  have hNewton : ∀ (R : ℝ) (h : N ≤ R),
      ∃ x ∈ closedBall (0 : StripW1p δ ((W b).restored R (hFramesN.trans h)).nativeChart.planes 4) r,
        x ∈ ((W b).restored R (hFramesN.trans h)).nativeChart.region ∧
        x ∈ (Mi.inverse ⟨R, hStartN.trans h⟩ (hNeck.trans h)).range ∧
        ((W b).restored R (hFramesN.trans h)).nativeChart.sectionMap x = 0 ∧
        ‖x‖ ≤ 2 * M * ‖((W b).restored R (hFramesN.trans h)).nativeChart.sectionMap 0‖ ∧
        ∀ y ∈ closedBall (0 : StripW1p δ ((W b).restored R (hFramesN.trans h)).nativeChart.planes 4) r,
          y ∈ (Mi.inverse ⟨R, hStartN.trans h⟩ (hNeck.trans h)).range →
          ((W b).restored R (hFramesN.trans h)).nativeChart.sectionMap y = 0 → y = x := by
    intro R h
    have hErrR := hT₁ R (hT₁N.trans h) ((W b).restored R (hFramesN.trans h))
    have hSizeR := hT₂ R (hT₂N.trans h)
    have hdefect : M * ‖((W b).restored R (hFramesN.trans h)).nativeChart.sectionMap 0‖ ≤ r / 2 := by
      have h1 : M * ‖((W b).restored R (hFramesN.trans h)).nativeChart.sectionMap 0‖ ≤
          M * (Ke * Real.exp (-(κ * R))) := mul_le_mul_of_nonneg_left hErrR hM.le
      have h2 : 0 ≤ M * (Ke * Real.exp (-(κ * R))) := by positivity
      nlinarith
    exact exists_zero_of_remainderEstimateAt G φ ((W b).restored R (hFramesN.trans h))
      (hEst R (hFramesN.trans h)) hK hM.le hr.le hrρ (Mi.inverse ⟨R, hStartN.trans h⟩ (hNeck.trans h))
      (Mi.right_inverse ⟨R, hStartN.trans h⟩ (hNeck.trans h)) (Mi.norm_le ⟨R, hStartN.trans h⟩ (hNeck.trans h))
      hsmall hdefect
  choose x hxBall hxRegion hxRange hxZero hxNorm hxUnique using hNewton
  let pair : PairCorrectionFamily (W b) :=
    { rate := κ
      rate_pos := hκ
      inverseBound := M
      inverseBound_pos := hM
      constant := 2 * M * Ke
      constant_nonneg := by positivity
      radius := r
      radius_pos := hr
      threshold := N
      frames_start_le := hFramesN
      inverse := fun R h ↦ Mi.inverse ⟨R, hStartN.trans h⟩ (hNeck.trans h)
      correction := fun R h ↦ x R h
      isCorrection := fun R h ↦ by
        refine ⟨(closedBall_subset_closedBall hrρ).trans (hEst R (hFramesN.trans h)).1,
          Mi.right_inverse ⟨R, hStartN.trans h⟩ (hNeck.trans h),
          Mi.norm_le ⟨R, hStartN.trans h⟩ (hNeck.trans h), hxBall R h, hxRegion R h, hxRange R h,
          hxZero R h, ?_, hxUnique R h⟩
        have hErrR := hT₁ R (hT₁N.trans h) ((W b).restored R (hFramesN.trans h))
        calc ‖x R h‖ ≤ 2 * M * ‖((W b).restored R (hFramesN.trans h)).nativeChart.sectionMap 0‖ :=
              hxNorm R h
          _ ≤ 2 * M * (Ke * Real.exp (-(κ * R))) :=
              mul_le_mul_of_nonneg_left hErrR (by positivity)
          _ = 2 * M * Ke * Real.exp (-(κ * R)) := by ring }
  exact ⟨{
    pair := pair
    start_le := hStartN
    slice_neck_le := hSliceN
    inverse_range := fun R h ↦ Mi.range_eq ⟨R, hStartN.trans h⟩ (hNeck.trans h)
    newtonConstant := K
    newtonConstant_nonneg := hK
    small := hsmall
    quadratic := fun R h u hu w hw' ↦
      (hEst R (hFramesN.trans h)).2 u (closedBall_subset_closedBall hrρ hu) w
        (closedBall_subset_closedBall hrρ hw')
    bound_lt := fun R h ↦ lt_of_le_of_lt (hT₂ R (hT₂N.trans h)) (half_lt_self hr)
    regionRadius := ρ
    radius_lt_region := hrρlt
    region := fun R ↦ (hEst R.val R.property).1
    cylinderRadius := rU
    cylinderRadius_pos := hrU0
    cylinder := hCyl
    valueBound := c
    value_le := fun R ↦ hcT _ _
    value_small := hrU }⟩

end Member

end JainFirst.Unconditional.StageCoherentCorrections

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.exists_member_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.exists_member_error

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.nonempty_coherentMember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.nonempty_coherentMember

module

public import JainFirst.Unconditional.CollarValueUniqueness.StageSupport

/-!
# Value uniqueness (absorption) for the coherent ordinary-stage correction family

Lane `collar_value_uniqueness`, agent O: the absorption step of blueprint action `collar-coverage`, for every coherent
ordinary-stage correction family `K : StageCoherentCorrectionFamily S C`
(`StageCoherentCorrections/Interfaces.lean`), every member `b` of its complete carrier (the base stage `∅` included).

For every member there are a tolerance `ν₀ > 0` and a later neck `N ≥ K.family.threshold` such that at every neck
`R ≥ N` every zero `y` of the literal restored equation `(K.family.preglue b R _).nativeChart.sectionMap` that lies in
the coordinate region, in the range of the family's own right inverse `K.family.inverse b R _` (equivalently in the
two-phase slice `C.slice b ⟨R, _⟩`), and whose continuous values are bounded by `ν₀`, satisfies
`‖y‖ ≤ 2 · K.family.inverseBound · ‖F(0)‖` and is the family's own correction `K.family.correction b R _`.

**The value reader.** The native chart (`StripSectionChart`) has no value reader. The restored equation is, by
definition, the restored spatial (offset) section of the coefficient tube `(K.family.preglue b R _).coefficientSection.tube`
(`StageSupport.sectionMap_eq_equation`, `StageSupport.equation_eq_spatialOffsetSection`), and its region is the tube's
region (`mem_region_chartState`). The value reader is that tube's `fullBoundedValue`, applied through the published
projection-only planes transport `literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val) ⟨R, _⟩`
(`NativeOrdinaryTwistedEquationReadout.lean`; it is the identity on the underlying jets, `literalCoefficientState_val`).

**Constants.** Only published data of the family and of its retained frames are used:
* the family's inverse bound `A = K.family.inverseBound`, right-inverse identity, inverse bound and uniqueness clause
  (`derivative_comp_inverse`, `norm_inverse_le`, `correction_unique`);
* the fibre Lipschitz constant `L` and fibre radius `r` of the retained frame bounds of the member
  (`Nonlinear.framedFibreLipschitz` at `((W b).axes, (W b).frames.bound, (W b).radius)`, uniform in the neck);
* the preglue error of the member (`exists_member_error`): `‖F(0)‖ ≤ K_e e^{−κR}` for every restored preglue of the
  representatives at all large `R`.
Then `ν₀ = min (r/2) (1/(4AL+1))`, and `N` is past the threshold, the error threshold and the neck where
`2 A K_e e^{−κR} ≤ K.family.radius`. The absorption is `Polygon.Close.norm_le_of_zero_mem_range` with the value form of
the remainder (`StageSupport.norm_le_of_zero_of_value`); the identification is `correction_unique`.

**Statements.**
* `exists_valueUniqueness` (T-O1), `exists_valueUniqueness_slice` (T-O2), and the consumer form
  `exists_valueUniqueness_tube` (the tube, its restored equation `coefficientSection.equation offset`, the inverse and the
  correction carried by `literalCoefficientState`): the shape of hypothesis `huniq` of
  `Gluing.stripCover_of_sliceCloseness` at every neck `R ≥ N` (dependent in the proof `K.family.threshold ≤ R`).
* `exists_common_valueUniqueness` (T-O3) and its slice and tube forms: one `ν₀` and one `N` for the whole carrier when
  it is finite; `*_of_packet`: the same under the hypotheses `hPacket`, `hreg` of the published existence theorem
  `nonempty_stageCoherentCorrectionFamily`, where finiteness is `finite_allStageBrokenConfigurations`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.CollarValueUniqueness.Stage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Pairwise.OrdinaryStagePreglue
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageRegularity
  JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
  JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Unconditional.StageCoherentCorrections (StageCoherentCorrectionFamily exists_member_error)
open JainFirst.Unconditional.StageGluing.Frames (retainedFrames)
open JainFirst.Unconditional.StageGluing.BaseCorrection
  (AllStageBrokenConfigurations exists_pos_le_of_finite exists_ge_of_finite finite_allStageBrokenConfigurations)
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- `1 ≤ 4` for the `L⁴` carriers (named, so that it cannot clash with another module of this namespace). -/
local instance stageFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw} {C : AllStagePhysicalPhaseSlices G φ hw S}

local notation "B" => AllStageBrokenConfigurations G φ P

/-! ## T-O1: one member -/

/-- **Value uniqueness at one member (T-O1).** For every coherent ordinary-stage correction family `K` and every member
`b` of the complete carrier there are a tolerance `ν₀ > 0` and a neck `N ≥ K.family.threshold` such that at every neck
`R ≥ N`, every zero `y` of the literal restored equation of the retained restored preglue in its coordinate region and
in the range of the family's right inverse, whose continuous values (the coefficient tube's value reader, through the
projection-only transport `literalCoefficientState`) are at most `ν₀`, satisfies `‖y‖ ≤ 2 A ‖F(0)‖` and is the family's
correction. -/
theorem exists_valueUniqueness (K : StageCoherentCorrectionFamily S C) (b : B) :
    ∃ ν₀ > (0 : ℝ), ∃ N ≥ K.family.threshold, ∀ (R : ℝ) (hR : K.family.threshold ≤ R), N ≤ R →
      ∀ y : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4,
        y ∈ (K.family.preglue b R hR).nativeChart.region →
        y ∈ (K.family.inverse b R hR).range →
        (K.family.preglue b R hR).nativeChart.sectionMap y = 0 →
        ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue
            (literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
              ⟨R, (K.family.frames_start_le b).trans hR⟩ y)‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).nativeChart.sectionMap 0‖ ∧
          y = K.family.correction b R hR := by
  obtain ⟨r, hr, -, L, hL, hLip⟩ := StageGluing.Nonlinear.framedFibreLipschitz G φ P hw b.stage
    (retainedFrames G φ hw b.left.val b.right.val).axes
    (retainedFrames G φ hw b.left.val b.right.val).frames.bound
    (retainedFrames G φ hw b.left.val b.right.val).radius
    (retainedFrames G φ hw b.left.val b.right.val).radius_pos
  obtain ⟨κ, hκ, Ke, -, hErr⟩ := exists_member_error hw b
  have hA : 0 < K.family.inverseBound := K.family.inverseBound_pos
  have hden : 0 < 4 * K.family.inverseBound * L + 1 := by positivity
  have hν₀ : 0 < min (r / 2) (1 / (4 * K.family.inverseBound * L + 1)) :=
    lt_min (by positivity) (by positivity)
  have hν₀r : min (r / 2) (1 / (4 * K.family.inverseBound * L + 1)) < r :=
    (min_le_left _ _).trans_lt (half_lt_self hr)
  have hsmall : 4 * K.family.inverseBound * L * min (r / 2) (1 / (4 * K.family.inverseBound * L + 1)) ≤ 1 := by
    have h1 : min (r / 2) (1 / (4 * K.family.inverseBound * L + 1)) ≤ 1 / (4 * K.family.inverseBound * L + 1) :=
      min_le_right _ _
    have h2 : 0 ≤ 4 * K.family.inverseBound * L := by positivity
    calc 4 * K.family.inverseBound * L * min (r / 2) (1 / (4 * K.family.inverseBound * L + 1))
        ≤ 4 * K.family.inverseBound * L * (1 / (4 * K.family.inverseBound * L + 1)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ ≤ 1 := by
          rw [mul_one_div]
          exact (div_le_one hden).2 (by linarith)
  have hTend : Tendsto (fun R : ℝ ↦ 2 * K.family.inverseBound * Ke * Real.exp (-(κ * R))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)).const_mul
      (2 * K.family.inverseBound * Ke)
    simpa [Function.comp_def] using h
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 ((hTend.eventually (gt_mem_nhds K.family.radius_pos)).mono
    fun _ h ↦ h.le)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hErr
  refine ⟨min (r / 2) (1 / (4 * K.family.inverseBound * L + 1)), hν₀, max (max T₁ T₂) K.family.threshold,
    le_max_right _ _, ?_⟩
  intro R hR hNR y hy hyQ hy0 hyv
  have hT₁R : T₁ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hNR
  have hT₂R : T₂ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hNR
  have hErrR := hT₁ R hT₁R (K.family.preglue b R hR)
  have hnorm : ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).nativeChart.sectionMap 0‖ :=
    norm_le_of_zero_of_value (K.family.preglue b R hR) hL
      (hLip _ _ _ _ _ R (K.family.preglue b R hR)
        ((retainedFrames G φ hw b.left.val b.right.val).restored_framed R ((K.family.frames_start_le b).trans hR)))
      (K.family.inverse b R hR) (K.derivative_comp_inverse b R hR) hA.le (K.norm_inverse_le b R hR)
      y hy hyQ hy0 hyv hν₀r hsmall
  refine ⟨hnorm, K.correction_unique b R hR y ?_ hyQ hy0⟩
  rw [mem_closedBall_zero_iff]
  calc ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).nativeChart.sectionMap 0‖ := hnorm
    _ ≤ 2 * K.family.inverseBound * (Ke * Real.exp (-(κ * R))) :=
        mul_le_mul_of_nonneg_left hErrR (by positivity)
    _ = 2 * K.family.inverseBound * Ke * Real.exp (-(κ * R)) := by ring
    _ ≤ K.family.radius := hT₂ R hT₂R

/-! ## T-O2: the two-phase slice -/

/-- **Value uniqueness at one member, slice form (T-O2).** The same with the two-phase slice `C.slice b ⟨R, _⟩` in
place of the range of the right inverse (they are equal: `StageCoherentCorrectionFamily.inverse_range`). -/
theorem exists_valueUniqueness_slice (K : StageCoherentCorrectionFamily S C) (b : B) :
    ∃ ν₀ > (0 : ℝ), ∃ N ≥ K.family.threshold, ∀ (R : ℝ) (hR : K.family.threshold ≤ R), N ≤ R →
      ∀ y : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4,
        y ∈ (K.family.preglue b R hR).nativeChart.region →
        y ∈ C.slice b ⟨R, K.source_start_le.trans hR⟩ →
        (K.family.preglue b R hR).nativeChart.sectionMap y = 0 →
        ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue
            (literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
              ⟨R, (K.family.frames_start_le b).trans hR⟩ y)‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).nativeChart.sectionMap 0‖ ∧
          y = K.family.correction b R hR := by
  obtain ⟨ν₀, hν₀, N, hN, hU⟩ := exists_valueUniqueness K b
  exact ⟨ν₀, hν₀, N, hN, fun R hR hNR y hy hyC hy0 hyv ↦
    hU R hR hNR y hy ((K.inverse_range b R hR).symm.le hyC) hy0 hyv⟩

/-! ## The consumer (tube) form -/

/-- **Value uniqueness at one member, tube form.** The same statement read in the source of the coefficient tube
`(K.family.preglue b R _).coefficientSection.tube`: its region, its value reader `fullBoundedValue`, its restored
equation `coefficientSection.equation offset` (the literal section of the native chart,
`sectionMap_eq_equation`), the family's right inverse and correction carried by the projection-only transport
`literalCoefficientState`. At every neck `R ≥ N` the second conjunct is hypothesis `huniq` of
`Gluing.stripCover_of_sliceCloseness` for `C R = tube`, `sec R = coefficientSection.equation offset`,
`Q R = literalCoefficientState ∘ K.family.inverse b R _` and `sol R = literalCoefficientState (K.family.correction b R _)`
(dependent in the proof of `K.family.threshold ≤ R`). -/
theorem exists_valueUniqueness_tube (K : StageCoherentCorrectionFamily S C) (b : B) :
    ∃ ν₀ > (0 : ℝ), ∃ N ≥ K.family.threshold, ∀ (R : ℝ) (hR : K.family.threshold ≤ R), N ≤ R →
      ∀ y ∈ (K.family.preglue b R hR).coefficientSection.tube.region,
        y ∈ ((literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
            ⟨R, (K.family.frames_start_le b).trans hR⟩).toContinuousLinearMap.comp
              (K.family.inverse b R hR)).range →
        (K.family.preglue b R hR).coefficientSection.equation (K.family.preglue b R hR).offset y = 0 →
        ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).offset‖ ∧
          y = literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
            ⟨R, (K.family.frames_start_le b).trans hR⟩ (K.family.correction b R hR) := by
  obtain ⟨ν₀, hν₀, N, hN, hU⟩ := exists_valueUniqueness K b
  exact ⟨ν₀, hν₀, N, hN, fun R hR hNR ↦
    tube_of_chart (K.family.preglue b R hR) (K.family.inverse b R hR) (K.family.correction b R hR)
      (hU R hR hNR)⟩

/-! ## T-O3: common constants on a finite carrier -/

/-- **Value uniqueness with common constants (T-O3).** If the carrier is finite, one tolerance `ν₀ > 0` and one neck
`N ≥ K.family.threshold` serve every member. -/
theorem exists_common_valueUniqueness (K : StageCoherentCorrectionFamily S C) [Finite B] :
    ∃ ν₀ > (0 : ℝ), ∃ N ≥ K.family.threshold, ∀ (b : B) (R : ℝ) (hR : K.family.threshold ≤ R), N ≤ R →
      ∀ y : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4,
        y ∈ (K.family.preglue b R hR).nativeChart.region →
        y ∈ (K.family.inverse b R hR).range →
        (K.family.preglue b R hR).nativeChart.sectionMap y = 0 →
        ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue
            (literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
              ⟨R, (K.family.frames_start_le b).trans hR⟩ y)‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).nativeChart.sectionMap 0‖ ∧
          y = K.family.correction b R hR := by
  choose ν hν N _ hU using fun b : B ↦ exists_valueUniqueness K b
  obtain ⟨ν₀, hν₀, hν₀le⟩ := exists_pos_le_of_finite ν hν
  obtain ⟨N₀, hN₀⟩ := exists_ge_of_finite N
  refine ⟨ν₀, hν₀, max N₀ K.family.threshold, le_max_right _ _, ?_⟩
  intro b R hR hNR y hy hyQ hy0 hyv
  exact hU b R hR ((hN₀ b).trans ((le_max_left _ _).trans hNR)) y hy hyQ hy0 (hyv.trans (hν₀le b))

/-- **T-O3, slice form.** -/
theorem exists_common_valueUniqueness_slice (K : StageCoherentCorrectionFamily S C) [Finite B] :
    ∃ ν₀ > (0 : ℝ), ∃ N ≥ K.family.threshold, ∀ (b : B) (R : ℝ) (hR : K.family.threshold ≤ R), N ≤ R →
      ∀ y : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4,
        y ∈ (K.family.preglue b R hR).nativeChart.region →
        y ∈ C.slice b ⟨R, K.source_start_le.trans hR⟩ →
        (K.family.preglue b R hR).nativeChart.sectionMap y = 0 →
        ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue
            (literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
              ⟨R, (K.family.frames_start_le b).trans hR⟩ y)‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).nativeChart.sectionMap 0‖ ∧
          y = K.family.correction b R hR := by
  obtain ⟨ν₀, hν₀, N, hN, hU⟩ := exists_common_valueUniqueness K
  exact ⟨ν₀, hν₀, N, hN, fun b R hR hNR y hy hyC hy0 hyv ↦
    hU b R hR hNR y hy ((K.inverse_range b R hR).symm.le hyC) hy0 hyv⟩

/-- **T-O3, tube form** (hypothesis `huniq` of `Gluing.stripCover_of_sliceCloseness` at every member and every neck
`R ≥ N`, with one `ν₀`). -/
theorem exists_common_valueUniqueness_tube (K : StageCoherentCorrectionFamily S C) [Finite B] :
    ∃ ν₀ > (0 : ℝ), ∃ N ≥ K.family.threshold, ∀ (b : B) (R : ℝ) (hR : K.family.threshold ≤ R), N ≤ R →
      ∀ y ∈ (K.family.preglue b R hR).coefficientSection.tube.region,
        y ∈ ((literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
            ⟨R, (K.family.frames_start_le b).trans hR⟩).toContinuousLinearMap.comp
              (K.family.inverse b R hR)).range →
        (K.family.preglue b R hR).coefficientSection.equation (K.family.preglue b R hR).offset y = 0 →
        ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).offset‖ ∧
          y = literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
            ⟨R, (K.family.frames_start_le b).trans hR⟩ (K.family.correction b R hR) := by
  obtain ⟨ν₀, hν₀, N, hN, hU⟩ := exists_common_valueUniqueness K
  exact ⟨ν₀, hν₀, N, hN, fun b R hR hNR ↦
    tube_of_chart (K.family.preglue b R hR) (K.family.inverse b R hR) (K.family.correction b R hR)
      (hU b R hR hNR)⟩

/-! ## T-O3 under the hypotheses of the published existence theorem -/

/-- **T-O3 under `hPacket` and `hreg`** (the hypotheses of `nonempty_stageCoherentCorrectionFamily` from which the
finiteness of the carrier is derived, `finite_allStageBrokenConfigurations`). -/
theorem exists_common_valueUniqueness_of_packet {rate : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (K : StageCoherentCorrectionFamily S C) :
    ∃ ν₀ > (0 : ℝ), ∃ N ≥ K.family.threshold, ∀ (b : B) (R : ℝ) (hR : K.family.threshold ≤ R), N ≤ R →
      ∀ y : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4,
        y ∈ (K.family.preglue b R hR).nativeChart.region →
        y ∈ (K.family.inverse b R hR).range →
        (K.family.preglue b R hR).nativeChart.sectionMap y = 0 →
        ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue
            (literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
              ⟨R, (K.family.frames_start_le b).trans hR⟩ y)‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).nativeChart.sectionMap 0‖ ∧
          y = K.family.correction b R hR :=
  haveI := finite_allStageBrokenConfigurations G φ hPacket P hw hreg
  exists_common_valueUniqueness K

/-- **T-O3 under `hPacket` and `hreg`, slice form.** -/
theorem exists_common_valueUniqueness_slice_of_packet {rate : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (K : StageCoherentCorrectionFamily S C) :
    ∃ ν₀ > (0 : ℝ), ∃ N ≥ K.family.threshold, ∀ (b : B) (R : ℝ) (hR : K.family.threshold ≤ R), N ≤ R →
      ∀ y : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4,
        y ∈ (K.family.preglue b R hR).nativeChart.region →
        y ∈ C.slice b ⟨R, K.source_start_le.trans hR⟩ →
        (K.family.preglue b R hR).nativeChart.sectionMap y = 0 →
        ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue
            (literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
              ⟨R, (K.family.frames_start_le b).trans hR⟩ y)‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).nativeChart.sectionMap 0‖ ∧
          y = K.family.correction b R hR :=
  haveI := finite_allStageBrokenConfigurations G φ hPacket P hw hreg
  exists_common_valueUniqueness_slice K

/-- **T-O3 under `hPacket` and `hreg`, tube form.** -/
theorem exists_common_valueUniqueness_tube_of_packet {rate : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (K : StageCoherentCorrectionFamily S C) :
    ∃ ν₀ > (0 : ℝ), ∃ N ≥ K.family.threshold, ∀ (b : B) (R : ℝ) (hR : K.family.threshold ≤ R), N ≤ R →
      ∀ y ∈ (K.family.preglue b R hR).coefficientSection.tube.region,
        y ∈ ((literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
            ⟨R, (K.family.frames_start_le b).trans hR⟩).toContinuousLinearMap.comp
              (K.family.inverse b R hR)).range →
        (K.family.preglue b R hR).coefficientSection.equation (K.family.preglue b R hR).offset y = 0 →
        ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue y‖ ≤ ν₀ →
        ‖y‖ ≤ 2 * K.family.inverseBound * ‖(K.family.preglue b R hR).offset‖ ∧
          y = literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
            ⟨R, (K.family.frames_start_le b).trans hR⟩ (K.family.correction b R hR) :=
  haveI := finite_allStageBrokenConfigurations G φ hPacket P hw hreg
  exists_common_valueUniqueness_tube K

end JainFirst.Unconditional.CollarValueUniqueness.Stage

module

public import JainFirst.Unconditional.CollarValueUniqueness.Stage
public import JainFirst.Unconditional.CollarValueUniqueness.Trine
public import JainFirst.Unconditional.Gluing.SliceCoverage
import all JainFirst.Unconditional.CollarValueUniqueness.StageSupport
import all JainFirst.Unconditional.CollarValueUniqueness.Stage
import all JainFirst.Unconditional.CollarValueUniqueness.TrineSupport
import all JainFirst.Unconditional.CollarValueUniqueness.Trine
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes

/-!
# Value uniqueness: non-vacuity and the consumer's total families (lane `collar_value_uniqueness`)

Facts found by the statement referee of the lane (`research/agents/collar_value_uniqueness/referee/Check.lean`),
ported into the lane.

* Ordinary family: `stage_region_of_small` (the region clause is implied by values below the retained tube radius);
  `stage_nonvacuous` (for every tolerance the family's own correction satisfies all four clauses at every large
  neck, so the uniqueness theorems are not vacuous); the total families `stageTube`, `stageSec`, `stageQ`,
  `stageSol` obtained by evaluating the retained tube, restored equation, carried inverse and carried correction at
  `max R N`; `stage_huniq` (for them the tube form is hypothesis `huniq` of `Gluing.stripCover_of_sliceCloseness`
  verbatim) and `stage_stripCover` (the published coverage reduction accepts them, with `hslice` and
  `SliceCloseness` as hypotheses).
* Local-S family: `trine_nonvacuous` (under `0 < rate`); the total families `trineTube`, `trineSec`, `trineQ`,
  `trineSol` at `max R N`, and `trine_stripCover_selected` (the same reduction at the selected datum of the original
  local packet).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.CollarValueUniqueness.Consumer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- `1 ≤ 4` for the `L⁴` carriers (named, so that it cannot clash with another module of this lane). -/
local instance consumerFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## 1. Ordinary all-stage family -/

section Ordinary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Pairwise.OrdinaryStagePreglue
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageRegularity
  JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
  JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Unconditional.StageCoherentCorrections (StageCoherentCorrectionFamily)
open JainFirst.Unconditional.StageGluing.Frames (retainedFrames)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ}
  {S : AllStageTwistedSourceThreshold G φ hw} {C : AllStagePhysicalPhaseSlices G φ hw S}


/-! ### 1c. The region clause is implied by small values; non-vacuity at the family's own correction -/

/-- Values below the retained tube radius of the member already place a state in the region (the region clause of
A is redundant once the tolerance is below that radius). -/
theorem stage_region_of_small (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : K.family.threshold ≤ R) (y : StripW1p δ (K.family.preglue b R hR).nativeChart.planes 4)
    (hy : ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue
      (literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
        ⟨R, (K.family.frames_start_le b).trans hR⟩ y)‖ < (retainedFrames G φ hw b.left.val b.right.val).radius) :
    y ∈ (K.family.preglue b R hR).nativeChart.region := by
  refine (literalCoefficientState_mem_region (retainedFrames G φ hw b.left.val b.right.val)
    ⟨R, (K.family.frames_start_le b).trans hR⟩ y).1 ?_
  obtain ⟨-, hrad, -⟩ := (retainedFrames G φ hw b.left.val b.right.val).restored_framed R
    ((K.family.frames_start_le b).trans hR)
  rw [SpatialStripTube.region_eq_fullBoundedValue_preimage, mem_preimage, mem_ball_zero_iff]
  exact hy.trans_le hrad

/-- **Non-vacuity of A.** For every tolerance `ν > 0`, at every large neck the family's own correction satisfies
all four clauses of T-O1 (region, range, equation, values `≤ ν`). -/
theorem stage_nonvacuous (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ N' : ℝ, ∀ (R : ℝ) (hR : K.family.threshold ≤ R), N' ≤ R →
      K.family.correction b R hR ∈ (K.family.preglue b R hR).nativeChart.region ∧
      K.family.correction b R hR ∈ (K.family.inverse b R hR).range ∧
      (K.family.preglue b R hR).nativeChart.sectionMap (K.family.correction b R hR) = 0 ∧
      ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue
          (literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
            ⟨R, (K.family.frames_start_le b).trans hR⟩ (K.family.correction b R hR))‖ ≤ ν := by
  obtain ⟨Cv, hCv, hval⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (E := Dart E → EuclideanSpace ℝ (Fin 2)) (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) δ hw.1.le
  have hTend : Tendsto (fun R : ℝ ↦ Cv * K.family.constant * Real.exp (-(K.family.rate * R)))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop K.family.rate_pos)).const_mul (Cv * K.family.constant)
    simpa [Function.comp_def] using h
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hTend.eventually (ge_mem_nhds hν))
  refine ⟨N', fun R hR hNR ↦ ⟨K.correction_mem_region b R hR, K.correction_mem_range b R hR,
    K.sectionMap_correction b R hR, ?_⟩⟩
  have hnorm : ‖literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
      ⟨R, (K.family.frames_start_le b).trans hR⟩ (K.family.correction b R hR)‖ =
      ‖K.family.correction b R hR‖ := by
    change ‖(literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
      ⟨R, (K.family.frames_start_le b).trans hR⟩ (K.family.correction b R hR)).val‖ =
      ‖(K.family.correction b R hR).val‖
    rw [literalCoefficientState_val]
  calc ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue
          (literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
            ⟨R, (K.family.frames_start_le b).trans hR⟩ (K.family.correction b R hR))‖
      ≤ ‖(K.family.preglue b R hR).coefficientSection.tube.fullBoundedValue‖ *
          ‖literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
            ⟨R, (K.family.frames_start_le b).trans hR⟩ (K.family.correction b R hR)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ Cv * ‖K.family.correction b R hR‖ := by
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right (hval _ _) (norm_nonneg _)
    _ ≤ Cv * (K.family.constant * Real.exp (-(K.family.rate * R))) :=
        mul_le_mul_of_nonneg_left (K.norm_correction_le b R hR) hCv.le
    _ = Cv * K.family.constant * Real.exp (-(K.family.rate * R)) := by ring
    _ ≤ ν := hN' R hNR

/-! ### 1d. Consumer fit: evaluation at `max R N` gives total families, and the tube form is `huniq` verbatim -/

theorem stage_neck_le_max (K : StageCoherentCorrectionFamily S C) {N : ℝ} (hN : K.family.threshold ≤ N)
    (R : ℝ) : K.family.threshold ≤ max R N :=
  hN.trans (le_max_right R N)

abbrev stagePlanes (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P) {N : ℝ}
    (hN : K.family.threshold ≤ N) (R : ℝ) : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
  Stage.tubePlanes (K.family.preglue b (max R N) (stage_neck_le_max K hN R))

abbrev stageTube (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P) {N : ℝ}
    (hN : K.family.threshold ≤ N) (R : ℝ) :
    SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ (stagePlanes K b hN R) :=
  (K.family.preglue b (max R N) (stage_neck_le_max K hN R)).coefficientSection.tube

abbrev stageSec (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P) {N : ℝ}
    (hN : K.family.threshold ≤ N) (R : ℝ) :
    StripW1p δ (stagePlanes K b hN R) 4 → StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 :=
  (K.family.preglue b (max R N) (stage_neck_le_max K hN R)).coefficientSection.equation
    (K.family.preglue b (max R N) (stage_neck_le_max K hN R)).offset

abbrev stageQ (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P) {N : ℝ}
    (hN : K.family.threshold ≤ N) (R : ℝ) :
    StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ] StripW1p δ (stagePlanes K b hN R) 4 :=
  (literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
    ⟨max R N, (K.family.frames_start_le b).trans (stage_neck_le_max K hN R)⟩).toContinuousLinearMap.comp
    (K.family.inverse b (max R N) (stage_neck_le_max K hN R))

abbrev stageSol (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P) {N : ℝ}
    (hN : K.family.threshold ≤ N) (R : ℝ) : StripW1p δ (stagePlanes K b hN R) 4 :=
  literalCoefficientState (retainedFrames G φ hw b.left.val b.right.val)
    ⟨max R N, (K.family.frames_start_le b).trans (stage_neck_le_max K hN R)⟩
    (K.family.correction b (max R N) (stage_neck_le_max K hN R))

/-- Hypothesis `huniq` of `stripCover_of_sliceCloseness`, verbatim, for the total families of member `b`. -/
theorem stage_huniq (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, ∃ hN : K.family.threshold ≤ N,
      ∀ R : ℝ, N < R → ∀ y ∈ (stageTube K b hN R).region, y ∈ (stageQ K b hN R).range →
        stageSec K b hN R y = 0 → ‖(stageTube K b hN R).fullBoundedValue y‖ ≤ ν₀ → y = stageSol K b hN R := by
  obtain ⟨ν₀, hν₀, N, hN, hU⟩ := Stage.exists_valueUniqueness_tube K b
  exact ⟨ν₀, hν₀, N, hN, fun R _ y hy hyQ hy0 hyv ↦
    (hU (max R N) (stage_neck_le_max K hN R) (le_max_right R N) y hy hyQ hy0 hyv).2⟩

/-- The published coverage reduction accepts it; `hslice` and `SliceCloseness` stay hypotheses (NOT proved). -/
theorem stage_stripCover (K : StageCoherentCorrectionFamily S C) (b : AllStageBrokenConfigurations G φ P) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, ∃ hN : K.family.threshold ≤ N,
      ∀ {L₀ L₁ : Set (Dart E → UnitSphere)} {input middle output : HamiltonianChord (P.data b.stage) L₀ L₁}
        (u : Strip (P.data b.stage) middle output) (v : Strip (P.data b.stage) input middle)
        (sl : ∀ R : ℝ, StripW1p δ (stagePlanes K b hN R) 4 →L[ℝ] (Fin 2 → ℝ)),
        (∀ R, N < R → ∀ x, sl R x = 0 → x ∈ (stageQ K b hN R).range) →
        Gluing.SliceCloseness (P.data b.stage) (stageTube K b hN) (stageSec K b hN) sl u v →
        ∀ w : ℕ → Strip (P.data b.stage) input output, Gluing.StripBrokenConverges (P.data b.stage) w u v →
          ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, N < R ∧ R₁ < R ∧ ∃ a : ℝ, ∀ z ∈ Floer.closedStrip,
            stripMap ((stageTube K b hN R).map (stageSol K b hN R)) z = stripMap (w m).map (z + (a, 0)) := by
  obtain ⟨ν₀, hν₀, N, hN, hU⟩ := stage_huniq K b
  exact ⟨ν₀, hν₀, N, hN, fun _ _ _ hslice hclose ↦
    Gluing.stripCover_of_sliceCloseness (P.data b.stage) hν₀ hslice hU hclose⟩

end Ordinary

/-! ## 2. Local-S family -/

section Trine

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.StripGluing JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Unconditional.TrineCoherentCorrections
  JainFirst.Pairwise.NativeBaseStage

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Y" => StripLp (E := TrineArcFibre) 4

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}


/-! ### 2c. Non-vacuity of B (under `0 < rate`) -/

section ValueBound

local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,TrineArcFibre) TrineProduct TrineArcFibre ∞

/-- The value readers of all original packets of one member are bounded uniformly in the neck (from the published
`exists_trineGluing_uniform_newtonBounds`). -/
theorem trine_valueBound {D₀ : StripData trineProductForm}
    {input middle output : HamiltonianChord D₀ globalTrine globalEquators}
    {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ₀ : ℝ}
    {L : TrineHeightIsolatedGluingData q₀ δ₀} {R : TrineHeightIsolatedGluingData q₁ δ₀}
    {ψ : Chart} {B : Bool → Submodule ℝ TrineArcFibre}
    (I : TrineHeightGluingInverseFamily L R ψ B) (hδ₀ : 0 ≤ δ₀) :
    ∃ Cv > (0 : ℝ), ∀ (ℓ : ℝ) (Z : Packet I ℓ), ‖Z.tube.fullBoundedValue‖ ≤ Cv := by
  obtain ⟨Cv, hCv, _, _, _, hBounds⟩ := exists_trineGluing_uniform_newtonBounds L.component R.component ψ B
    I.left_alignment I.right_alignment I.middle_data I.whole_data I.radius I.neighbourhood I.chart_radius hδ₀
    I.radius_pos 0 le_rfl
  exact ⟨Cv, hCv, fun ℓ Z ↦ (hBounds ℓ Z).1⟩

end ValueBound

/-- **Non-vacuity of B.** For every tolerance `ν > 0`, at every large neck the family's own correction satisfies all
four clauses of T-T1. (Term-mode destructuring: `obtain` on this goal times out at `isDefEq`, as the authors noted.) -/
theorem trine_nonvacuous (C : TrineCoherentCorrectionFamily A hδ Csl) (hrate : 0 < rate)
    (b : TrineHeightBrokenConfigurations D) {ν : ℝ} (hν : 0 < ν) :
    ∃ N' : ℝ, ∀ (ℓ : ℝ) (h : C.neck ≤ ℓ), N' ≤ ℓ →
      C.correction b ℓ h ∈ (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.region ∧
      C.correction b ℓ h ∈ (C.right_inverse b ℓ h).range ∧
      offsetSection (A.branches b).inverse (originalPacket A b ℓ (C.original_neck_le.trans h))
        (originalOffset A b ℓ (C.original_neck_le.trans h)) (C.correction b ℓ h) = 0 ∧
      ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue (C.correction b ℓ h)‖ ≤ ν := by
  refine (trine_valueBound (A.branches b).inverse hδ).elim fun Cv hCv ↦ ?_
  have hTend : Tendsto (fun ℓ : ℝ ↦ Cv * (2 * C.bound * A.error_constant) * Real.exp (-(rate * ℓ)))
      atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hrate)).const_mul (Cv * (2 * C.bound * A.error_constant))
    simpa [Function.comp_def] using h
  refine (eventually_atTop.1 (hTend.eventually (ge_mem_nhds hν))).elim fun N' hN' ↦ ?_
  refine ⟨N', fun ℓ h hNℓ ↦ ⟨C.correction_region b ℓ h, C.correction_range b ℓ h, C.equation_zero b ℓ h, ?_⟩⟩
  calc ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue (C.correction b ℓ h)‖
      ≤ ‖(originalPacket A b ℓ (C.original_neck_le.trans h)).tube.fullBoundedValue‖ *
          ‖C.correction b ℓ h‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ Cv * ‖C.correction b ℓ h‖ :=
        mul_le_mul_of_nonneg_right (hCv.2 ℓ (originalPacket A b ℓ (C.original_neck_le.trans h)))
          (norm_nonneg _)
    _ ≤ Cv * ((2 * C.bound * A.error_constant) * Real.exp (-(rate * ℓ))) :=
        mul_le_mul_of_nonneg_left (C.correction_norm b ℓ h) hCv.1.le
    _ = Cv * (2 * C.bound * A.error_constant) * Real.exp (-(rate * ℓ)) := by ring
    _ ≤ ν := hN' ℓ hNℓ

/-! ### 2d. Consumer fit at the selected datum: evaluation at `max R N` -/

theorem trine_neck_le_max (C : TrineCoherentCorrectionFamily A hδ Csl) {N : ℝ} (hN : C.neck ≤ N) (R : ℝ) :
    C.neck ≤ max R N :=
  hN.trans (le_max_right R N)

abbrev trinePlanes (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) (N R : ℝ) : Bool → ℝ → Submodule ℝ TrineArcFibre :=
  Trine.memberPlanes A b (max R N)

abbrev trineTube (C : TrineCoherentCorrectionFamily A hδ Csl) (b : TrineHeightBrokenConfigurations D) {N : ℝ}
    (hN : C.neck ≤ N) (R : ℝ) : SpatialStripTube I₃ (M := TrineProduct) δ (trinePlanes A b N R) :=
  (originalPacket A b (max R N) (C.original_neck_le.trans (trine_neck_le_max C hN R))).tube

abbrev trineSec (C : TrineCoherentCorrectionFamily A hδ Csl) (b : TrineHeightBrokenConfigurations D) {N : ℝ}
    (hN : C.neck ≤ N) (R : ℝ) : StripW1p δ (trinePlanes A b N R) 4 → Y :=
  offsetSection (A.branches b).inverse
    (originalPacket A b (max R N) (C.original_neck_le.trans (trine_neck_le_max C hN R)))
    (originalOffset A b (max R N) (C.original_neck_le.trans (trine_neck_le_max C hN R)))

abbrev trineQ (C : TrineCoherentCorrectionFamily A hδ Csl) (b : TrineHeightBrokenConfigurations D) {N : ℝ}
    (hN : C.neck ≤ N) (R : ℝ) : Y →L[ℝ] StripW1p δ (trinePlanes A b N R) 4 :=
  C.right_inverse b (max R N) (trine_neck_le_max C hN R)

abbrev trineSol (C : TrineCoherentCorrectionFamily A hδ Csl) (b : TrineHeightBrokenConfigurations D) {N : ℝ}
    (hN : C.neck ≤ N) (R : ℝ) : StripW1p δ (trinePlanes A b N R) 4 :=
  C.correction b (max R N) (trine_neck_le_max C hN R)

/-- At the selected datum (no rate hypothesis, no finiteness hypothesis): hypothesis `huniq` verbatim for the total
families of every member, and the published coverage reduction accepts it (`hslice`, `SliceCloseness` stay
hypotheses, NOT proved). -/
theorem trine_stripCover_selected (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b : TrineHeightBrokenConfigurations (F.data a),
      (∀ R : ℝ, N < R → ∀ y ∈ (trineTube C b hN R).region, y ∈ (trineQ C b hN R).range →
        trineSec C b hN R y = 0 → ‖(trineTube C b hN R).fullBoundedValue y‖ ≤ ν₀ → y = trineSol C b hN R) ∧
      ∀ {input middle output : HamiltonianChord (F.data a) globalTrine globalEquators}
        (u : Strip (F.data a) middle output) (v : Strip (F.data a) input middle)
        (sl : ∀ R : ℝ, StripW1p δ (trinePlanes A b N R) 4 →L[ℝ] (Fin 2 → ℝ)),
        (∀ R, N < R → ∀ x, sl R x = 0 → x ∈ (trineQ C b hN R).range) →
        Gluing.SliceCloseness (F.data a) (trineTube C b hN) (trineSec C b hN) sl u v →
        ∀ w : ℕ → Strip (F.data a) input output, Gluing.StripBrokenConverges (F.data a) w u v →
          ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, N < R ∧ R₁ < R ∧ ∃ a' : ℝ, ∀ z ∈ Floer.closedStrip,
            stripMap ((trineTube C b hN R).map (trineSol C b hN R)) z = stripMap (w m).map (z + (a', 0)) :=
  (Trine.exists_valueUniqueness_uniform_of_originalLocalPacket ε hε hπ F a hPacket C).elim fun ν₀ hν ↦
    hν.2.elim fun N hN ↦
      have hU : ∀ b : TrineHeightBrokenConfigurations (F.data a),
          ∀ R : ℝ, N < R → ∀ y ∈ (trineTube C b hN.1 R).region, y ∈ (trineQ C b hN.1 R).range →
            trineSec C b hN.1 R y = 0 → ‖(trineTube C b hN.1 R).fullBoundedValue y‖ ≤ ν₀ →
            y = trineSol C b hN.1 R :=
        fun b R _ y hy hyQ hyz hyv ↦
          (hN.2 b (max R N) (trine_neck_le_max C hN.1 R) (le_max_right R N) y hy hyQ hyz hyv).2
      ⟨ν₀, hν.1, N, hN.1, fun b ↦ ⟨hU b, fun _ _ _ hslice hclose ↦
        Gluing.stripCover_of_sliceCloseness (F.data a) hν.1 hslice (hU b) hclose⟩⟩

end Trine

end JainFirst.Unconditional.CollarValueUniqueness.Consumer

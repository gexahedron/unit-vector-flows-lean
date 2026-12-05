module

public import JainFirst.Unconditional.StageGluing.Correction.Main
public import JainFirst.Unconditional.OrdinaryStage.Main
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-! Audit of the correction of one broken pair (agent `spc`).

1. `example`s: the published statement `RestoredErrorForEvery G φ` and the new statement
   `PairCorrection G φ` hold with no hypothesis beyond the graph data.
2. Non-vacuity: for generic axes, a weight of every member and a member `P₀`, the member `P` of
   `mixedRegularityAll` (equal to `P₀` off the height stages) is regular, and every matching broken
   pair of every stage `s ≠ ∅` has retained corrections and the conclusion of `PairCorrection`
   (`correction_nonvacuous_member`); the same along the whole order of choices
   (`correction_nonvacuous_order`).
3. Statement check (module-private section, it unfolds the non-exposed `RestoredPreglue.nativeChart`):
   the retained correction is a zero of the literal restored equation
   `B.coefficientSection.equation B.offset` of the retained restored preglue `B`, whose centre value
   is the offset `B.offset` (`correction_literal_equation`).
4. Enforced axiom guards for every public theorem and definition of `Correction/`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Correction.Audit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Correction
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.RightInverse (RestoredErrorForEvery)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## 1. The two statements, with no further hypothesis -/

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : RestoredErrorForEvery G φ :=
  restoredErrorForEvery G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : PairCorrection G φ :=
  pairCorrection G φ

/-- The unfolded form of `PairCorrection` for one regular member, stage `s ≠ ∅` and chord triple. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw)
    (s : Finset E) (hs : s ≠ ∅) (input middle output : mixedStageChord G (P.data s) s) :
    ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
        ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
          ∃ (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
              StripW1p δ ((retainedFrames G φ hw u v).restored R hR).nativeChart.planes 4)
            (x : StripW1p δ ((retainedFrames G φ hw u v).restored R hR).nativeChart.planes 4),
            closedBall (0 : StripW1p δ ((retainedFrames G φ hw u v).restored R hR).nativeChart.planes 4)
                r ⊆ ((retainedFrames G φ hw u v).restored R hR).nativeChart.region ∧
            (fderiv ℝ ((retainedFrames G φ hw u v).restored R hR).nativeChart.sectionMap 0).comp Q =
              ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ M ∧
            x ∈ closedBall (0 : StripW1p δ
              ((retainedFrames G φ hw u v).restored R hR).nativeChart.planes 4) r ∧
            x ∈ ((retainedFrames G φ hw u v).restored R hR).nativeChart.region ∧
            x ∈ Q.range ∧ ((retainedFrames G φ hw u v).restored R hR).nativeChart.sectionMap x = 0 ∧
            ‖x‖ ≤ C * Real.exp (-(κ * R)) ∧
            ∀ y ∈ closedBall (0 : StripW1p δ
                ((retainedFrames G φ hw u v).restored R hR).nativeChart.planes 4) r,
              y ∈ Q.range → ((retainedFrames G φ hw u v).restored R hR).nativeChart.sectionMap y = 0 →
                y = x :=
  pairCorrection G φ P hw hreg s hs input middle output

/-- The retained corrections exist for every pair of every stage `s ≠ ∅` of a regular member, and
their correction solves the restored equation with the exponential bound at the retained rate. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw) {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (R : ℝ) (hR : (retainedCorrection hw hreg hs u v).start ≤ R) :
    ((retainedFrames G φ hw u v).restored R
        ((retainedCorrection hw hreg hs u v).frames_start_le.trans hR)).nativeChart.sectionMap
        ((retainedCorrection hw hreg hs u v).correction R hR) = 0 ∧
      ‖(retainedCorrection hw hreg hs u v).correction R hR‖ ≤
        (retainedCorrection hw hreg hs u v).constant *
          Real.exp (-(correctionRate hw hs input middle output * R)) ∧
      0 < correctionRate hw hs input middle output :=
  ⟨(retainedCorrection hw hreg hs u v).sectionMap_correction R hR,
    (retainedCorrection hw hreg hs u v).correction_norm_le R hR,
    correctionRate_pos hw hs input middle output⟩

/-! ## 2. Non-vacuity -/

/-- For generic axes, a weight of every member and a member `P₀`: the member of
`mixedRegularityAll` (equal to `P₀` off the height stages) is regular, and every matching broken pair
of every stage `s ≠ ∅` has retained corrections and the conclusion of `PairCorrection` at the
retained rate. -/
theorem correction_nonvacuous_member {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3)
    (ha : GenericHeightAxes G φ a) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : HilbertParameters) (δ : ℝ)
    (hW : ∀ P : OrdinaryStageFamily G φ a F aL, StageWeight G φ P δ)
    (P₀ : OrdinaryStageFamily G φ a F aL) :
    ∃ P : OrdinaryStageFamily G φ a F aL,
      (∀ s : Finset E, ¬ HeightStage G s → P.data s = P₀.data s) ∧
      AllStripsRegular G φ P (hW P) ∧
      ∀ (s : Finset E) (hs : s ≠ ∅) (input middle output : mixedStageChord G (P.data s) s)
        (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
        Nonempty (RetainedCorrection (hW P) hs u v) ∧
        ∃ M > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
          ∀ hR : (retainedFrames G φ (hW P) u v).frames.start ≤ R,
            CorrectedAt ((retainedFrames G φ (hW P) u v).restored R hR) M r
              (C * Real.exp (-(correctionRate (hW P) hs input middle output * R))) := by
  obtain ⟨P, hP, hreg⟩ := mixedRegularityAll G φ a ha F aL δ hW P₀
  refine ⟨P, hP, hreg (hW P), fun s hs input middle output u v ↦
    ⟨nonempty_retainedCorrection (hW P) (hreg (hW P)) hs u v, ?_⟩⟩
  obtain ⟨M, hM, C, hC, r, hr, R₀, hR₀⟩ :=
    exists_correction_threshold G φ P (hW P) (hreg (hW P)) s hs input middle output u v
  exact ⟨M, hM, C, hC, r, hr, eventually_atTop.2 ⟨R₀, hR₀⟩⟩

/-- The same along the whole order of choices: generic axes exist, a cap, any selector of the shape
accepted by `mixedRegularityAllOrder`, the class is nonempty for `0 < εL < π`, and for every `P₀` an
actual regular member whose every pair of every stage `s ≠ ∅` has retained corrections. -/
theorem correction_nonvacuous_order {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hE : Nonempty E) :
    ∃ a : Dart E → Vec3, GenericHeightAxes G φ a ∧ ∃ ε > (0 : ℝ), HeightWeightCap G φ a ε ∧
      ∀ {εL : ℝ}, 0 < εL → εL < Real.pi →
      ∀ (Rsel : ℝ → ℝ → TrineAmbient.TrineKleinHilbertHeightFamily εL → HilbertParameters → Prop),
        (∀ β : ℝ, 0 < β → ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
          ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
            Rsel rate δ F aL) →
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < ε ∧
          ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters),
            Rsel rate δ F aL ∧ Nonempty (OrdinaryStageFamily G φ a F aL) ∧
            ∀ P₀ : OrdinaryStageFamily G φ a F aL,
              ∃ P : OrdinaryStageFamily G φ a F aL, ∃ hw : StageWeight G φ P δ,
                P.data ∅ = P₀.data ∅ ∧ AllStripsRegular G φ P hw ∧
                ∀ (s : Finset E) (hs : s ≠ ∅)
                  (input middle output : mixedStageChord G (P.data s) s)
                  (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
                  Nonempty (RetainedCorrection hw hs u v) := by
  obtain ⟨a, ha, hne⟩ := exists_genericHeightAxes_forall_packet_nonempty G φ hE
  obtain ⟨ε, hcap, hsel⟩ := mixedRegularityAllOrder G φ a ha
  refine ⟨a, ha, ε, hcap.1, hcap, fun {εL} hε hπ Rsel hR ↦ ?_⟩
  obtain ⟨rate, hrate, δ, hδ, hδε, F, aL, hRF, hW, hAll⟩ := hsel Rsel hR
  refine ⟨rate, hrate, δ, hδ, hδε, F, aL, hRF, hne F aL hε hπ, fun P₀ ↦ ?_⟩
  obtain ⟨P, hP, hreg⟩ := hAll P₀
  exact ⟨P, hW P, hP ∅ (fun h ↦ h.1 rfl), hreg (hW P), fun s hs i m o u v ↦
    nonempty_retainedCorrection (hW P) (hreg (hW P)) hs u v⟩

end JainFirst.Unconditional.StageGluing.Correction.Audit

end

/-! ## 3. Statement check against the literal restored equation

Stated in a module-private section: the statement identifies the source of `B.nativeChart.sectionMap`
with that of `B.coefficientSection.equation B.offset`, which unfolds the non-exposed
`RestoredPreglue.nativeChart`. -/

noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Correction.Audit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Correction
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The retained correction is a zero of the literal restored equation
`B.coefficientSection.equation B.offset` of the retained restored preglue `B` (the section map of the
native chart is that equation), and the centre value of that equation is the offset `B.offset`, the
weighted physical residual of the literal preglue. -/
theorem correction_literal_equation {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw) {s : Finset E} (hs : s ≠ ∅)
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (R : ℝ) (hR : (retainedCorrection hw hreg hs u v).start ≤ R) :
    ((retainedFrames G φ hw u v).restored R
        ((retainedCorrection hw hreg hs u v).frames_start_le.trans hR)).nativeChart.sectionMap =
      ((retainedFrames G φ hw u v).restored R
        ((retainedCorrection hw hreg hs u v).frames_start_le.trans hR)).coefficientSection.equation
        ((retainedFrames G φ hw u v).restored R
          ((retainedCorrection hw hreg hs u v).frames_start_le.trans hR)).offset ∧
    ((retainedFrames G φ hw u v).restored R
        ((retainedCorrection hw hreg hs u v).frames_start_le.trans hR)).coefficientSection.equation
        ((retainedFrames G φ hw u v).restored R
          ((retainedCorrection hw hreg hs u v).frames_start_le.trans hR)).offset
        ((retainedCorrection hw hreg hs u v).correction R hR) = 0 ∧
    ((retainedFrames G φ hw u v).restored R
        ((retainedCorrection hw hreg hs u v).frames_start_le.trans hR)).coefficientSection.equation
        ((retainedFrames G φ hw u v).restored R
          ((retainedCorrection hw hreg hs u v).frames_start_le.trans hR)).offset 0 =
      ((retainedFrames G φ hw u v).restored R
        ((retainedCorrection hw hreg hs u v).frames_start_le.trans hR)).offset := by
  refine ⟨by rfl, ?_, CoefficientSection.equation_zero _ _⟩
  exact (retainedCorrection hw hreg hs u v).sectionMap_correction R hR

end JainFirst.Unconditional.StageGluing.Correction.Audit

end

/-! ## 4. Enforced axiom guards -/

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.physicalPreglue_of_originalConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.physicalPreglue_of_originalConstruction

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.physicalPreglue_map_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.physicalPreglue_map_unique

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.restoredPreglue_map_eq_of_ne_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.restoredPreglue_map_eq_of_ne_empty

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.restoredPreglue_sectionMap_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.restoredPreglue_sectionMap_zero

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.restoredPreglue_offset_norm_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.restoredPreglue_offset_norm_ae

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.restoredPreglue_centre_norm_eq_of_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.restoredPreglue_centre_norm_eq_of_map_eq

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.restoredPreglue_centre_norm_eq_of_ne_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.restoredPreglue_centre_norm_eq_of_ne_empty

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.restoredErrorForEvery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.restoredErrorForEvery

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.retainedFrames_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.retainedFrames_error

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.correctionRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.correctionRate

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.correctionRate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.correctionRate_spec

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.correctionRate_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.correctionRate_pos

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.exists_correction_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.exists_correction_threshold

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.pairCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.pairCorrection

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.nonempty_retainedCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.nonempty_retainedCorrection

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.retainedCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.retainedCorrection

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.closedBall_subset_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.closedBall_subset_region

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.inverse_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.inverse_right

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.inverse_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.inverse_norm_le

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correction_mem_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correction_mem_closedBall

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correction_mem_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correction_mem_region

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correction_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correction_mem_range

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.sectionMap_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.sectionMap_correction

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correction_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correction_norm_le

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correction_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correction_unique

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correctedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.correctedAt

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.eventually_correctedAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.RetainedCorrection.eventually_correctedAt

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.Audit.correction_nonvacuous_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.Audit.correction_nonvacuous_member

/-- info: 'JainFirst.Unconditional.StageGluing.Correction.Audit.correction_nonvacuous_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.Audit.correction_nonvacuous_order

/-- info: '_private.JainFirst.Unconditional.StageGluing.Correction.Audit.0.JainFirst.Unconditional.StageGluing.Correction.Audit.correction_literal_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Correction.Audit.correction_literal_equation

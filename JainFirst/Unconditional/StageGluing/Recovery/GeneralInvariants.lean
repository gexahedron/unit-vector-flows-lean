module

public import JainFirst.Unconditional.StageGluing.Recovery.General
public import JainFirst.Unconditional.StageGluing.Recovery.Invariants
import all JainFirst.Floer.StripTopologyCore

/-!
# Classes, energies, nonstationarity and quotient points of a general correction family

Lane `rcs`, consult 024 (Q3). For a pair family `C : PairCorrectionFamily W` (`General.lean`) of one retained framed
family `W` of a matching pair `(u, v)` (any stage, `∅` included), from the eventual all-stage supplied-zero theorems
`eventually_retainedFrames_nativeStrip_class_add_allStage` (`Pairwise/NativeBaseStagePreglueClass.lean:211`),
`eventually_retainedFrames_nativeStrip_energy_add_allStage` and
`eventually_retainedFrames_nativeStrip_nonstationary_allStage` (`Pairwise/NativeBaseStagePreglueEnergy.lean:70, 86`):
eventually in `R`, the recovery has the class `[u] + [v]`, exactly the energy `E(u) + E(v)`, and (if `u` or `v` moves)
is nonstationary; the energies converge along every cofinal filter (no finiteness).

For a carrier family `S : StageCorrectionFamily P hw` with a finite carrier: one later common neck
`N ≥ S.threshold` for all three (`StageCorrectionFamily.exists_invariantNeck`), actions 4 and 5
(`General.classAdditionAt`, `General.totalEnergyAt`), their eventual forms, nonstationarity, and the original quotient
point of the recovery with the class and energy sums of the two original quotient points of the member
(`StageCorrectionFamily.exists_quotientNeck`). `General.recoveryProperties` gives all six for every general family
with a finite carrier.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance recoveryGeneralInvariantsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## One pair -/

namespace PairCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {δ : ℝ} {hw : StageWeight G φ P δ} {W : RetainedFrames G φ hw u v}

/-- **Class addition for one pair**, eventually in `R`. -/
theorem eventually_polygonClass_add (C : PairCorrectionFamily W) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : C.threshold ≤ R,
      (C.nativeStrip R hR).polygonClass = u.polygonClass + v.polygonClass := by
  filter_upwards [NativeRestoredStage.eventually_retainedFrames_nativeStrip_class_add_allStage G φ P u v W]
    with R h hR
  exact h (C.frames_start_le.trans hR) (C.correction R hR) (C.correction_mem_region R hR)
    (C.sectionMap_correction R hR)

/-- **Exact energy addition for one pair**, eventually in `R`. -/
theorem eventually_energy_add (C : PairCorrectionFamily W) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : C.threshold ≤ R, (C.nativeStrip R hR).energy = u.energy + v.energy := by
  filter_upwards [NativeRestoredStage.eventually_retainedFrames_nativeStrip_energy_add_allStage G φ P u v W]
    with R h hR
  exact h (C.frames_start_le.trans hR) (C.correction R hR) (C.correction_mem_region R hR)
    (C.sectionMap_correction R hR)

/-- **Nonstationarity for one pair** (one component moves), eventually in `R`. -/
theorem eventually_nonstationary (C : PairCorrectionFamily W) (hMoving : u.Nonstationary ∨ v.Nonstationary) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : C.threshold ≤ R, (C.nativeStrip R hR).Nonstationary := by
  filter_upwards [NativeRestoredStage.eventually_retainedFrames_nativeStrip_nonstationary_allStage G φ P u v W
    hMoving] with R h hR
  exact h (C.frames_start_le.trans hR) (C.correction R hR) (C.correction_mem_region R hR)
    (C.sectionMap_correction R hR)

/-- **Total-energy convergence for one pair** along every cofinal filter of neck lengths `≥ threshold`. -/
theorem tendsto_energy (C : PairCorrectionFamily W) {ι : Type*} {p : Filter ι} (length : ι → ℝ)
    (hLength : Tendsto length p atTop) (hNeck : ∀ i, C.threshold ≤ length i) :
    Tendsto (fun i ↦ (C.nativeStrip (length i) (hNeck i)).energy) p (𝓝 (u.energy + v.energy)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hLength.eventually C.eventually_energy_add] with i hi
  exact (hi (hNeck i)).symm

/-- The original quotient point of a nonstationary recovery. -/
def quotient (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R)
    (hns : (C.nativeStrip R hR).Nonstationary) : StripModuli input output :=
  stripPoint (P.data stage) input output ⟨C.nativeStrip R hR, hns⟩

theorem quotient_energy (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R)
    (hns : (C.nativeStrip R hR).Nonstationary) : (C.quotient R hR hns).energy = (C.nativeStrip R hR).energy :=
  StripModuli.energy_mk _

theorem quotient_polygonClass (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R)
    (hns : (C.nativeStrip R hR).Nonstationary) :
    (C.quotient R hR hns).polygonClass = (C.nativeStrip R hR).polygonClass :=
  StripModuli.polygonClass_mk _

end PairCorrectionFamily

/-! ## The complete carrier -/

namespace StageCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}

/-- **The invariant neck of a general family**: for a finite carrier, one neck `N ≥ threshold` past which, for every
member, the recovery is nonstationary, has the sum of the two original component classes and exactly the sum of their
energies. -/
theorem exists_invariantNeck (S : StageCorrectionFamily P hw)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
      (S.nativeStrip b R (hN.trans hR)).Nonstationary ∧
        (S.nativeStrip b R (hN.trans hR)).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass ∧
        (S.nativeStrip b R (hN.trans hR)).energy = b.left.val.energy + b.right.val.energy := by
  have hEv : ∀ᶠ R : ℝ in atTop, ∀ b : AllStageBrokenConfigurations G φ P, ∀ hR : S.threshold ≤ R,
      (S.nativeStrip b R hR).Nonstationary ∧
        (S.nativeStrip b R hR).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass ∧
        (S.nativeStrip b R hR).energy = b.left.val.energy + b.right.val.energy := by
    have := hFin
    refine Filter.eventually_all.2 fun b ↦ ?_
    filter_upwards [(S.toPair b).eventually_nonstationary (Or.inl b.left.property),
      (S.toPair b).eventually_polygonClass_add, (S.toPair b).eventually_energy_add] with R h₁ h₂ h₃ hR
    exact ⟨h₁ hR, h₂ hR, h₃ hR⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 hEv
  exact ⟨max S.threshold T, le_max_left _ _, fun b R hR ↦ hT R ((le_max_right _ _).trans hR) b _⟩

/-- Class addition, eventual form. -/
theorem eventually_classAddition (S : StageCorrectionFamily P hw)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∀ᶠ R : ℝ in atTop, ∀ (b : AllStageBrokenConfigurations G φ P) (hR : S.threshold ≤ R),
      (S.nativeStrip b R hR).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass := by
  obtain ⟨N, hN, h⟩ := S.exists_invariantNeck hFin
  filter_upwards [eventually_ge_atTop N] with R hR b _
  exact (h b R hR).2.1

/-- Exact energy addition past a later common neck. -/
theorem exists_energyNeck (S : StageCorrectionFamily P hw)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
      (S.nativeStrip b R (hN.trans hR)).energy = b.left.val.energy + b.right.val.energy := by
  obtain ⟨N, hN, h⟩ := S.exists_invariantNeck hFin
  exact ⟨N, hN, fun b R hR ↦ (h b R hR).2.2⟩

/-- Exact energy addition, eventual form. -/
theorem eventually_energyAddition (S : StageCorrectionFamily P hw)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∀ᶠ R : ℝ in atTop, ∀ (b : AllStageBrokenConfigurations G φ P) (hR : S.threshold ≤ R),
      (S.nativeStrip b R hR).energy = b.left.val.energy + b.right.val.energy := by
  obtain ⟨N, hN, h⟩ := S.exists_invariantNeck hFin
  filter_upwards [eventually_ge_atTop N] with R hR b _
  exact (h b R hR).2.2

/-- Total-energy convergence for every member along every cofinal filter of neck lengths `≥ threshold`. -/
theorem tendsto_energy (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, S.threshold ≤ length i) :
    Tendsto (fun i ↦ (S.nativeStrip b (length i) (hNeck i)).energy) p
      (𝓝 (b.left.val.energy + b.right.val.energy)) :=
  (S.toPair b).tendsto_energy length hLength hNeck

/-- Nonstationarity past a later common neck. -/
theorem exists_nonstationaryNeck (S : StageCorrectionFamily P hw)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
      (S.nativeStrip b R (hN.trans hR)).Nonstationary := by
  obtain ⟨N, hN, h⟩ := S.exists_invariantNeck hFin
  exact ⟨N, hN, fun b R hR ↦ (h b R hR).1⟩

/-- Nonstationarity, eventual form. -/
theorem eventually_nonstationary (S : StageCorrectionFamily P hw)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∀ᶠ R : ℝ in atTop, ∀ (b : AllStageBrokenConfigurations G φ P) (hR : S.threshold ≤ R),
      (S.nativeStrip b R hR).Nonstationary := by
  obtain ⟨N, hN, h⟩ := S.exists_invariantNeck hFin
  filter_upwards [eventually_ge_atTop N] with R hR b _
  exact (h b R hR).1

/-- **The original quotient point of a nonstationary recovery** of a member. -/
def quotient (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : S.threshold ≤ R) (hns : (S.nativeStrip b R hR).Nonstationary) : StripModuli b.input b.output :=
  stripPoint (P.data b.stage) b.input b.output ⟨S.nativeStrip b R hR, hns⟩

theorem quotient_energy (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : S.threshold ≤ R) (hns : (S.nativeStrip b R hR).Nonstationary) :
    (S.quotient b R hR hns).energy = (S.nativeStrip b R hR).energy :=
  StripModuli.energy_mk _

theorem quotient_polygonClass (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : S.threshold ≤ R) (hns : (S.nativeStrip b R hR).Nonstationary) :
    (S.quotient b R hR hns).polygonClass = (S.nativeStrip b R hR).polygonClass :=
  StripModuli.polygonClass_mk _

/-- **Quotient points past a later common neck**: for a finite carrier, one neck `N ≥ threshold` past which, for every
member, the recovery is nonstationary and its quotient point has the sum of the classes and the sum of the energies
of the two original quotient points of the member. -/
theorem exists_quotientNeck (S : StageCorrectionFamily P hw)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : S.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
      ∃ hns : (S.nativeStrip b R (hN.trans hR)).Nonstationary,
        (S.quotient b R (hN.trans hR) hns).polygonClass =
            (carrierLeftPoint b).polygonClass + (carrierRightPoint b).polygonClass ∧
          (S.quotient b R (hN.trans hR) hns).energy = (carrierLeftPoint b).energy + (carrierRightPoint b).energy := by
  obtain ⟨N, hN, h⟩ := S.exists_invariantNeck hFin
  refine ⟨N, hN, fun b R hR ↦ ⟨(h b R hR).1, ?_, ?_⟩⟩
  · rw [S.quotient_polygonClass, (h b R hR).2.1, left_polygonClass, right_polygonClass]
  · rw [S.quotient_energy, (h b R hR).2.2, left_energy, right_energy]

/-- Total-energy convergence with the original quotient-point energies as the limit. -/
theorem tendsto_energy_quotientPoints (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, S.threshold ≤ length i) :
    Tendsto (fun i ↦ (S.nativeStrip b (length i) (hNeck i)).energy) p
      (𝓝 ((carrierLeftPoint b).energy + (carrierRightPoint b).energy)) := by
  rw [← left_energy, ← right_energy]
  exact S.tendsto_energy b length hLength hNeck

end StageCorrectionFamily

/-! ## Actions 4 and 5 and all six for a general family -/

namespace General

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}

/-- **Action 4 for every general family with a finite carrier.** -/
theorem classAdditionAt (S : StageCorrectionFamily P hw) (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ClassAdditionAt S := by
  obtain ⟨N, hN, h⟩ := S.exists_invariantNeck hFin
  exact ⟨N, hN, fun b R hR ↦ (h b R hR).2.1⟩

/-- **Action 5 for every general family with a finite carrier.** -/
theorem totalEnergyAt (S : StageCorrectionFamily P hw) (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    TotalEnergyAt S :=
  ⟨S.exists_energyNeck hFin, fun b _ _ length hLength hNeck ↦ S.tendsto_energy b length hLength hNeck⟩

/-- **All six for every general family with a finite carrier.** -/
theorem recoveryProperties (S : StageCorrectionFamily P hw) (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    RecoveryProperties S :=
  ⟨smoothRecoveryAt S, physicalEquationAt S, finiteEnergyAt S, classAdditionAt S hFin, totalEnergyAt S hFin,
    physicalJetsAt S⟩

end General

end JainFirst.Unconditional.StageGluing.Recovery

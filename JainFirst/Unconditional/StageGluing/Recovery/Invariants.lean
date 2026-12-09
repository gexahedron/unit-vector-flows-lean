module

public import JainFirst.Unconditional.StageGluing.Recovery.Interfaces
public import JainFirst.Pairwise.NativeBaseStagePreglueEnergy
import all JainFirst.Floer.StripTopologyCore

/-!
# Actions 4–5 of the recovery lane: class addition, total energy; nonstationarity and quotient points

For a family `A` (`Family.lean`, a retained choice of the completed correction) whose carrier is finite (for the
retained family: `finite_allStageBrokenConfigurations`, from the original local packet), one later common neck
`N ≥ A.threshold` is obtained from the eventual all-stage supplied-zero theorems
`eventually_retainedFrames_nativeStrip_nonstationary_allStage` (`Pairwise/NativeBaseStagePreglueEnergy.lean:86`),
`eventually_retainedFrames_nativeStrip_class_add_allStage` (`Pairwise/NativeBaseStagePreglueClass.lean:211`) and
`eventually_retainedFrames_nativeStrip_energy_add_allStage` (`Pairwise/NativeBaseStagePreglueEnergy.lean:70`) at every
member of the carrier (`exists_invariantNeck`). No neck is chosen inside the family. Past `N`, for every member:

* the recovered strip is nonstationary, its integral class is the sum of the two original component classes
  (action 4, `classAdditionAt`) and its energy is exactly the sum of their energies (action 5 (i));
* the total energies converge along every cofinal filter of neck lengths `≥ A.threshold` (action 5 (ii),
  `tendsto_energy`, from the eventual energy equality of the member; no finiteness needed);
* the original quotient point of the recovered strip (`quotient`) has the sums of the classes and energies of the
  two original quotient points of the member (`carrierLeftPoint`, `carrierRightPoint`, every stage, `∅` included;
  `exists_quotientNeck`).

The eventual forms (`eventually_*`) are recorded as well. This is the only module of `Recovery/` that imports the
class and energy lemmas; `Family`, `Interfaces`, `Pointwise` and `Jets` do not import it.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeRestoredStage (ProperStageBrokenConfigurations)
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance recoveryInvariantsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The original quotient points of the two components of a member of the carrier -/

section Carrier

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

/-- The original isolated quotient point of the left component (`middle → output`) of a member of the carrier. -/
def carrierLeftPoint : (b : AllStageBrokenConfigurations G φ P) → StripModuli b.middle b.output
  | .inl b => b.2.2.2.2.1.val
  | .inr b => b.2.2.2.1.val

/-- The original isolated quotient point of the right component (`input → middle`) of a member of the carrier. -/
def carrierRightPoint : (b : AllStageBrokenConfigurations G φ P) → StripModuli b.input b.middle
  | .inl b => b.2.2.2.2.2.val
  | .inr b => b.2.2.2.2.val

/-- The left representative represents the original left quotient point (every stage, `∅` included). -/
theorem left_point (b : AllStageBrokenConfigurations G φ P) :
    stripPoint (P.data b.stage) b.middle b.output b.left = carrierLeftPoint b := by
  cases b with
  | inl b => exact b.leftRepresentative_point
  | inr b => exact Quotient.out_eq _

/-- The right representative represents the original right quotient point (every stage, `∅` included). -/
theorem right_point (b : AllStageBrokenConfigurations G φ P) :
    stripPoint (P.data b.stage) b.input b.middle b.right = carrierRightPoint b := by
  cases b with
  | inl b => exact b.rightRepresentative_point
  | inr b => exact Quotient.out_eq _

/-- **Representative energy = quotient-point energy** (left component, every stage, `∅` included). -/
theorem left_energy (b : AllStageBrokenConfigurations G φ P) :
    b.left.val.energy = (carrierLeftPoint b).energy := by
  rw [← left_point b]
  exact (StripModuli.energy_mk b.left).symm

/-- **Representative energy = quotient-point energy** (right component, every stage, `∅` included). -/
theorem right_energy (b : AllStageBrokenConfigurations G φ P) :
    b.right.val.energy = (carrierRightPoint b).energy := by
  rw [← right_point b]
  exact (StripModuli.energy_mk b.right).symm

/-- Representative class = quotient-point class (left component). -/
theorem left_polygonClass (b : AllStageBrokenConfigurations G φ P) :
    b.left.val.polygonClass = (carrierLeftPoint b).polygonClass :=
  congrArg StripModuli.polygonClass (left_point b)

/-- Representative class = quotient-point class (right component). -/
theorem right_polygonClass (b : AllStageBrokenConfigurations G φ P) :
    b.right.val.polygonClass = (carrierRightPoint b).polygonClass :=
  congrArg StripModuli.polygonClass (right_point b)

end Carrier

namespace AllStageCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  {hreg : AllStripsRegular G φ P hw}

/-! ## One later common neck for nonstationarity, classes and energies -/

/-- **The invariant neck**: for a finite carrier, one neck `N ≥ threshold` past which, for every member, the recovered
strip is nonstationary, has the sum of the two original component classes and exactly the sum of their energies. From
the three eventual all-stage supplied-zero theorems at every member and `Filter.eventually_all`. -/
theorem exists_invariantNeck (A : AllStageCorrectionFamily P hw hreg)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : A.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
      (A.nativeStrip b R (hN.trans hR)).Nonstationary ∧
        (A.nativeStrip b R (hN.trans hR)).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass ∧
        (A.nativeStrip b R (hN.trans hR)).energy = b.left.val.energy + b.right.val.energy := by
  have hEv : ∀ᶠ R : ℝ in atTop, ∀ b : AllStageBrokenConfigurations G φ P,
      ∀ (hR : (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ R)
        (x : StripW1p δ ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.planes 4)
        (hx : x ∈ ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.region)
        (hz : ((retainedFrames G φ hw b.left.val b.right.val).restored R hR).nativeChart.sectionMap x = 0),
        (NativeRestoredStage.retainedFrames_nativeStrip G φ (retainedFrames G φ hw b.left.val b.right.val) R hR x hx
            hz).Nonstationary ∧
          (NativeRestoredStage.retainedFrames_nativeStrip G φ (retainedFrames G φ hw b.left.val b.right.val) R hR x
              hx hz).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass ∧
          (NativeRestoredStage.retainedFrames_nativeStrip G φ (retainedFrames G φ hw b.left.val b.right.val) R hR x
              hx hz).energy = b.left.val.energy + b.right.val.energy := by
    have := hFin
    refine Filter.eventually_all.2 fun b ↦ ?_
    filter_upwards [
      NativeRestoredStage.eventually_retainedFrames_nativeStrip_nonstationary_allStage G φ P b.left.val
        b.right.val (retainedFrames G φ hw b.left.val b.right.val) (Or.inl b.left.property),
      NativeRestoredStage.eventually_retainedFrames_nativeStrip_class_add_allStage G φ P b.left.val
        b.right.val (retainedFrames G φ hw b.left.val b.right.val),
      NativeRestoredStage.eventually_retainedFrames_nativeStrip_energy_add_allStage G φ P b.left.val
        b.right.val (retainedFrames G φ hw b.left.val b.right.val)] with R h₁ h₂ h₃ hR x hx hz
    exact ⟨h₁ hR x hx hz, h₂ hR x hx hz, h₃ hR x hx hz⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 hEv
  refine ⟨max A.threshold T, le_max_left _ _, fun b R hR ↦ ?_⟩
  have hR₀ : A.threshold ≤ R := (le_max_left _ _).trans hR
  exact hT R ((le_max_right _ _).trans hR) b ((A.frames_start_le b).trans hR₀) (A.correction b R hR₀)
    (A.correction_mem_region b R hR₀) (A.sectionMap_correction b R hR₀)

/-! ## Action 4: class addition -/

/-- **Action 4 on every family with a finite carrier** (`strip-gluing--stage-class-addition`). -/
theorem classAdditionAt (A : AllStageCorrectionFamily P hw hreg)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) : ClassAdditionAt A := by
  obtain ⟨N, hN, h⟩ := A.exists_invariantNeck hFin
  exact ⟨N, hN, fun b R hR ↦ (h b R hR).2.1⟩

/-- Class addition, eventual form (one threshold for the whole carrier). -/
theorem eventually_classAddition (A : AllStageCorrectionFamily P hw hreg)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∀ᶠ R : ℝ in atTop, ∀ (b : AllStageBrokenConfigurations G φ P) (hR : A.threshold ≤ R),
      (A.nativeStrip b R hR).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass := by
  obtain ⟨N, hN, h⟩ := A.exists_invariantNeck hFin
  filter_upwards [eventually_ge_atTop N] with R hR b _
  exact (h b R hR).2.1

/-! ## Action 5: exact energy addition and total-energy convergence -/

/-- Exact energy addition past one later common neck (action 5 (i)). -/
theorem exists_energyNeck (A : AllStageCorrectionFamily P hw hreg)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : A.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
      (A.nativeStrip b R (hN.trans hR)).energy = b.left.val.energy + b.right.val.energy := by
  obtain ⟨N, hN, h⟩ := A.exists_invariantNeck hFin
  exact ⟨N, hN, fun b R hR ↦ (h b R hR).2.2⟩

/-- Exact energy addition, eventual form. -/
theorem eventually_energyAddition (A : AllStageCorrectionFamily P hw hreg)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∀ᶠ R : ℝ in atTop, ∀ (b : AllStageBrokenConfigurations G φ P) (hR : A.threshold ≤ R),
      (A.nativeStrip b R hR).energy = b.left.val.energy + b.right.val.energy := by
  obtain ⟨N, hN, h⟩ := A.exists_invariantNeck hFin
  filter_upwards [eventually_ge_atTop N] with R hR b _
  exact (h b R hR).2.2

/-- **Total-energy convergence** (action 5 (ii)) for every member of every family, along every cofinal indexing filter
of neck lengths `≥ threshold`: from the eventual exact energy addition of that member
(`eventually_retainedFrames_nativeStrip_energy_add_allStage`) composed with the cofinality of the neck lengths. -/
theorem tendsto_energy (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ) (hLength : Tendsto length p atTop)
    (hNeck : ∀ i, A.threshold ≤ length i) :
    Tendsto (fun i ↦ (A.nativeStrip b (length i) (hNeck i)).energy) p
      (𝓝 (b.left.val.energy + b.right.val.energy)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hLength.eventually
    (NativeRestoredStage.eventually_retainedFrames_nativeStrip_energy_add_allStage G φ P b.left.val b.right.val
      (retainedFrames G φ hw b.left.val b.right.val))] with i hi
  exact (hi ((A.frames_start_le b).trans (hNeck i)) (A.correction b (length i) (hNeck i))
    (A.correction_mem_region b (length i) (hNeck i)) (A.sectionMap_correction b (length i) (hNeck i))).symm

/-- **Action 5 on every family with a finite carrier** (`gluing-convergence--proper-stage-total-energy`). -/
theorem totalEnergyAt (A : AllStageCorrectionFamily P hw hreg)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) : TotalEnergyAt A :=
  ⟨A.exists_energyNeck hFin, fun b _ _ length hLength hNeck ↦ A.tendsto_energy b length hLength hNeck⟩

/-! ## Nonstationarity and the quotient point of the recovered strip -/

/-- Nonstationarity past one later common neck. -/
theorem exists_nonstationaryNeck (A : AllStageCorrectionFamily P hw hreg)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : A.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
      (A.nativeStrip b R (hN.trans hR)).Nonstationary := by
  obtain ⟨N, hN, h⟩ := A.exists_invariantNeck hFin
  exact ⟨N, hN, fun b R hR ↦ (h b R hR).1⟩

/-- Nonstationarity, eventual form. -/
theorem eventually_nonstationary (A : AllStageCorrectionFamily P hw hreg)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∀ᶠ R : ℝ in atTop, ∀ (b : AllStageBrokenConfigurations G φ P) (hR : A.threshold ≤ R),
      (A.nativeStrip b R hR).Nonstationary := by
  obtain ⟨N, hN, h⟩ := A.exists_invariantNeck hFin
  filter_upwards [eventually_ge_atTop N] with R hR b _
  exact (h b R hR).1

/-- **The original quotient point of a nonstationary recovered strip** (a point of the original translation quotient
of `P.data b.stage` between the full chords `b.input`, `b.output`). -/
def quotient (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : A.threshold ≤ R) (hns : (A.nativeStrip b R hR).Nonstationary) : StripModuli b.input b.output :=
  stripPoint (P.data b.stage) b.input b.output ⟨A.nativeStrip b R hR, hns⟩

/-- The quotient point has the energy of the recovered strip. -/
theorem quotient_energy (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : A.threshold ≤ R) (hns : (A.nativeStrip b R hR).Nonstationary) :
    (A.quotient b R hR hns).energy = (A.nativeStrip b R hR).energy :=
  StripModuli.energy_mk _

/-- The quotient point has the class of the recovered strip. -/
theorem quotient_polygonClass (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : A.threshold ≤ R) (hns : (A.nativeStrip b R hR).Nonstationary) :
    (A.quotient b R hR hns).polygonClass = (A.nativeStrip b R hR).polygonClass :=
  StripModuli.polygonClass_mk _

/-- **Quotient points past one later common neck**: for a finite carrier, one neck `N ≥ threshold` past which, for
every member, the recovered strip is nonstationary and its quotient point has the sum of the classes and the sum of
the energies of the two original quotient points of the member. -/
theorem exists_quotientNeck (A : AllStageCorrectionFamily P hw hreg)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    ∃ N : ℝ, ∃ hN : A.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
      ∃ hns : (A.nativeStrip b R (hN.trans hR)).Nonstationary,
        (A.quotient b R (hN.trans hR) hns).polygonClass =
            (carrierLeftPoint b).polygonClass + (carrierRightPoint b).polygonClass ∧
          (A.quotient b R (hN.trans hR) hns).energy = (carrierLeftPoint b).energy + (carrierRightPoint b).energy := by
  obtain ⟨N, hN, h⟩ := A.exists_invariantNeck hFin
  refine ⟨N, hN, fun b R hR ↦ ⟨(h b R hR).1, ?_, ?_⟩⟩
  · rw [A.quotient_polygonClass, (h b R hR).2.1, left_polygonClass, right_polygonClass]
  · rw [A.quotient_energy, (h b R hR).2.2, left_energy, right_energy]

/-- Action 5 (ii) with the original quotient-point energies as the limit. -/
theorem tendsto_energy_quotientPoints (A : AllStageCorrectionFamily P hw hreg)
    (b : AllStageBrokenConfigurations G φ P) {ι : Type*} {p : Filter ι} (length : ι → ℝ)
    (hLength : Tendsto length p atTop) (hNeck : ∀ i, A.threshold ≤ length i) :
    Tendsto (fun i ↦ (A.nativeStrip b (length i) (hNeck i)).energy) p
      (𝓝 ((carrierLeftPoint b).energy + (carrierRightPoint b).energy)) := by
  rw [← left_energy, ← right_energy]
  exact A.tendsto_energy b length hLength hNeck

end AllStageCorrectionFamily

end JainFirst.Unconditional.StageGluing.Recovery

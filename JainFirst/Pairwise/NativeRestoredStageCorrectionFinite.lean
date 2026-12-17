module

public import JainFirst.Pairwise.NativeRestoredStageCorrection
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Floer.IsolatedStripCore
public import JainFirst.Floer.StripOrbitEnergy
public import JainFirst.Floer.StripTopologyCore
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore

/-!
# Actual corrections on the complete finite proper-stage broken carrier

The carrier includes every nonempty stage, all three full original chords
and both complete original isolated quotient fibres. Its finiteness follows
from the original chord-finiteness theorem and the explicitly supplied
finiteness of those isolated fibres. No energy or index filter is used.

Representatives and the canonical retained frame family are fixed before
the common positive rate, radius, numerical bounds and neck threshold.
Only numerical bounds are relaxed: each packet keeps its original inverse,
correction, restored equation, weight and physical map. The original
exponential bound proves that this same correction lies in the common
smaller ball. All sufficiently long necks then yield actual nonstationary
native strips with the original class and quotient-energy sums.

Whole isolated-fibre finiteness remains an explicit input. No base-stage,
smooth neck dependence, quotient collar, coverage or global uniqueness is
asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open Floer.SplitProduct
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere

local instance restoredStageCorrectionFiniteExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance restoredStageCorrectionFiniteManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

variable {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

/-- Every original proper-stage broken isolated configuration, with all
three complete ordered chord paths and both whole quotient fibres. -/
abbrev ProperStageBrokenConfigurations :=
  Σ stage : {s : Finset E // s ≠ ∅},
    Σ input : mixedStageChord G (P.data stage.val) stage.val,
      Σ output : mixedStageChord G (P.data stage.val) stage.val,
        Σ middle : mixedStageChord G (P.data stage.val) stage.val,
          IsolatedStrip middle output × IsolatedStrip input middle

namespace ProperStageBrokenConfigurations

variable {G φ P}

/-- The left representative is fixed by the original quotient point,
before every neck length and every gluing constant. -/
def leftRepresentative (b : ProperStageBrokenConfigurations G φ P) :
    {u : Strip (P.data b.1.val) b.2.2.2.1 b.2.2.1 // u.Nonstationary} :=
  Quotient.out b.2.2.2.2.1.val

/-- The right representative is fixed by the original quotient point. -/
def rightRepresentative (b : ProperStageBrokenConfigurations G φ P) :
    {v : Strip (P.data b.1.val) b.2.1 b.2.2.2.1 // v.Nonstationary} :=
  Quotient.out b.2.2.2.2.2.val

theorem leftRepresentative_point (b : ProperStageBrokenConfigurations G φ P) :
    stripPoint (P.data b.1.val) b.2.2.2.1 b.2.2.1 b.leftRepresentative =
      b.2.2.2.2.1.val := Quotient.out_eq _

theorem rightRepresentative_point (b : ProperStageBrokenConfigurations G φ P) :
    stripPoint (P.data b.1.val) b.2.1 b.2.2.2.1 b.rightRepresentative =
      b.2.2.2.2.2.val := Quotient.out_eq _

theorem leftRepresentative_energy (b : ProperStageBrokenConfigurations G φ P) :
    b.leftRepresentative.val.energy = b.2.2.2.2.1.val.energy := by
  rw [← b.leftRepresentative_point]
  exact (StripModuli.energy_mk b.leftRepresentative).symm

theorem rightRepresentative_energy (b : ProperStageBrokenConfigurations G φ P) :
    b.rightRepresentative.val.energy = b.2.2.2.2.2.val.energy := by
  rw [← b.rightRepresentative_point]
  exact (StripModuli.energy_mk b.rightRepresentative).symm

/-- Exactly the canonical retained frames of these original representatives. -/
def frames (b : ProperStageBrokenConfigurations G φ P) {δ : ℝ}
    (hw : StageWeight G φ P δ) :
    RetainedFrames G φ hw b.leftRepresentative.val b.rightRepresentative.val :=
  retainedFrames G φ hw b.leftRepresentative.val b.rightRepresentative.val

end ProperStageBrokenConfigurations

/-- Original chord finiteness supplies the chord factors; only finiteness
of the complete original isolated fibres remains an input. -/
theorem properStageBrokenConfigurations_finite
    (hFinite : ∀ (stage : Finset E), stage ≠ ∅ →
      ∀ (i o : mixedStageChord G (P.data stage) stage), Finite (IsolatedStrip i o)) :
    Finite (ProperStageBrokenConfigurations G φ P) := by
  let (s : Finset E) : Finite (mixedStageChord G (P.data s) s) :=
    chordFiniteness G φ axes F aL P s
  let (s : {s : Finset E // s ≠ ∅}) (i o : mixedStageChord G (P.data s.val) s.val) :
      Finite (IsolatedStrip i o) := hFinite s.val s.property i o
  dsimp only [ProperStageBrokenConfigurations]
  infer_instance

section Bounds

variable {G φ P}

/-- Relax numerical bounds while retaining the exact original inverse,
state, equation and physical map. Membership in the smaller ball is an
explicit proven property of that same correction. -/
def RestoredStageCorrectionData.withBounds
    {stage : Finset E} {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {R δ M r rate amplitude M' r' rate' amplitude' : ℝ}
    {B : RestoredPreglue G φ P u v R δ}
    (C : RestoredStageCorrectionData B M r rate amplitude)
    (hM : M ≤ M') (hr : r' ≤ r) (hSmall : ‖C.correction‖ ≤ r')
    (hBound : ‖C.correction‖ ≤ amplitude' * Real.exp (-(rate' * R))) :
    RestoredStageCorrectionData B M' r' rate' amplitude' where
  inverse := C.inverse
  inverse_eq := C.inverse_eq
  inverse_norm := C.inverse_norm.trans hM
  correction := C.correction
  correction_ball := mem_closedBall_zero_iff.mpr hSmall
  correction_region := C.correction_region
  correction_range := C.correction_range
  equation_zero := C.equation_zero
  norm_by_offset := C.norm_by_offset.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by norm_num)) (norm_nonneg _))
  correction_norm := hBound
  unique_in_range := fun y hy hyRange hyZero ↦
    C.unique_in_range y (closedBall_subset_closedBall hr hy) hyRange hyZero

end Bounds

variable {δ : ℝ} (hw : StageWeight G φ P δ)

/-- One actual family on the full finite original broken carrier. The
positive quantitative constants and threshold precede every neck and
every correction. Original native class and energy sums are retained. -/
structure RetainedStageCorrectionFiniteData where
  rate : ℝ
  rate_pos : 0 < rate
  inverse_bound : ℝ
  inverse_pos : 0 < inverse_bound
  source_radius : ℝ
  source_pos : 0 < source_radius
  amplitude : ℝ
  amplitude_pos : 0 < amplitude
  neck : ℝ
  neck_pos : 0 < neck
  frames_start_le : ∀ b : ProperStageBrokenConfigurations G φ P, (b.frames hw).frames.start ≤ neck
  corrections : ∀ (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : neck ≤ R),
    RestoredStageCorrectionData ((b.frames hw).restored R ((frames_start_le b).trans hR))
      inverse_bound source_radius rate amplitude
  nonstationary : ∀ (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : neck ≤ R),
    (retainedStageCorrection_nativeStrip G φ (b.frames hw) R
      ((frames_start_le b).trans hR) (corrections b R hR)).Nonstationary
  polygonClass : ∀ (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : neck ≤ R),
    (retainedStageCorrection_nativeStrip G φ (b.frames hw) R
      ((frames_start_le b).trans hR) (corrections b R hR)).polygonClass =
        b.leftRepresentative.val.polygonClass + b.rightRepresentative.val.polygonClass
  energy : ∀ (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : neck ≤ R),
    (retainedStageCorrection_nativeStrip G φ (b.frames hw) R
      ((frames_start_le b).trans hR) (corrections b R hR)).energy =
        b.2.2.2.2.1.val.energy + b.2.2.2.2.2.val.energy

namespace RetainedStageCorrectionFiniteData

variable {G φ P hw}

/-- Actual native recovery of the packet already chosen at this neck. -/
def nativeStrip (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R) :
    Strip (P.data b.1.val) b.2.1 b.2.2.1 :=
  retainedStageCorrection_nativeStrip G φ (b.frames hw) R
    ((A.frames_start_le b).trans hR) (A.corrections b R hR)

@[simp] theorem nativeStrip_map (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R) :
    (A.nativeStrip b R hR).map =
      ((b.frames hw).restored R ((A.frames_start_le b).trans hR)).nativeChart.map
        (A.corrections b R hR).correction := rfl

/-- The original quotient point of this same constructed native strip. -/
def quotient (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.neck ≤ R) :
    StripModuli b.2.1 b.2.2.1 :=
  stripPoint (P.data b.1.val) b.2.1 b.2.2.1
    ⟨A.nativeStrip b R hR, A.nonstationary b R hR⟩

/-- Along every cofinal family of original retained necks, the actual
native energies tend to the sum of the two original quotient energies.
That energy is already exactly the same sum throughout the retained interval. -/
theorem tendsto_energy (A : RetainedStageCorrectionFiniteData G φ P hw)
    (b : ProperStageBrokenConfigurations G φ P)
    {ι : Type*} {p : Filter ι} (length : ι → ℝ)
    (_hLength : Tendsto length p atTop) (hNeck : ∀ i, A.neck ≤ length i) :
    Tendsto (fun i ↦ (A.nativeStrip b (length i) (hNeck i)).energy)
      p (𝓝 (b.2.2.2.2.1.val.energy + b.2.2.2.2.2.val.energy)) := by
  apply tendsto_const_nhds.congr'
  exact Filter.Eventually.of_forall (fun i ↦ (A.energy b (length i) (hNeck i)).symm)

end RetainedStageCorrectionFiniteData

private theorem finite_positive_lower_bound {ι : Type} [Finite ι]
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ c > (0 : ℝ), ∀ i, c ≤ f i := by
  classical
  let := Fintype.ofFinite ι
  let S := insert (1 : ℝ) (Finset.univ.image f)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.min' hS, ?_, ?_⟩
  · apply (Finset.lt_min'_iff _ _).2
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · norm_num
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hf i
  · intro i
    exact Finset.min'_le S _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

private theorem finite_positive_upper_bound {ι : Type} [Finite ι]
    (f : ι → ℝ) : ∃ c > (0 : ℝ), ∀ i, f i ≤ c := by
  classical
  let := Fintype.ofFinite ι
  let S := insert (1 : ℝ) (Finset.univ.image f)
  have hS : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.max' hS, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one
      (Finset.le_max' S 1 (Finset.mem_insert_self _ _))
  · intro i
    exact Finset.le_max' S _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- Construct one quantitative native correction family on every
original proper-stage broken pair. The sole finite-carrier input is
finiteness of the complete original isolated fibres; all analytic and
native-recovery conclusions are proved for the unchanged retained data. -/
theorem exists_retainedStageCorrectionFiniteData
    (hRegular : AllStripsRegular G φ P hw)
    (hFinite : ∀ (stage : Finset E), stage ≠ ∅ →
      ∀ (i o : mixedStageChord G (P.data stage) stage), Finite (IsolatedStrip i o)) :
    Nonempty (RetainedStageCorrectionFiniteData G φ P hw) := by
  classical
  let Broken := ProperStageBrokenConfigurations G φ P
  let : Finite Broken := properStageBrokenConfigurations_finite G φ P hFinite
  let := Fintype.ofFinite Broken
  have hBranches (b : Broken) :
      ∃ rate > (0 : ℝ), ∃ M > (0 : ℝ), ∃ r > (0 : ℝ), ∃ amplitude > (0 : ℝ),
        ∀ᶠ R : ℝ in atTop, ∀ hR : (b.frames hw).frames.start ≤ R,
          Nonempty (RestoredStageCorrectionData ((b.frames hw).restored R hR)
            M r rate amplitude) := by
    obtain ⟨rate, hRate, hPairs⟩ := exists_retainedStage_corrections G φ P hw hRegular
      b.1.val b.1.property b.2.1 b.2.2.2.1 b.2.2.1
    obtain ⟨M, hM, r, hr, amplitude, hAmplitude, hCorrections⟩ :=
      hPairs b.leftRepresentative.val b.rightRepresentative.val
    exact ⟨rate, hRate, M, hM, r, hr, amplitude, hAmplitude, hCorrections⟩
  choose rate hRate M hM radius hRadius amplitude hAmplitude hCorrections using hBranches
  obtain ⟨κ, hκ, hκb⟩ := finite_positive_lower_bound rate hRate
  obtain ⟨ρ, hρ, hρb⟩ := finite_positive_lower_bound radius hRadius
  obtain ⟨M₀, hM₀, hM₀b⟩ := finite_positive_upper_bound M
  obtain ⟨A₀, hA₀, hA₀b⟩ := finite_positive_upper_bound amplitude
  have hEach (b : Broken) : ∀ᶠ R : ℝ in atTop,
      (b.frames hw).frames.start ≤ R ∧
      ∀ hR : (b.frames hw).frames.start ≤ R,
        ∃ C : RestoredStageCorrectionData ((b.frames hw).restored R hR) M₀ ρ κ A₀,
          (retainedStageCorrection_nativeStrip G φ (b.frames hw) R hR C).Nonstationary ∧
          (retainedStageCorrection_nativeStrip G φ (b.frames hw) R hR C).polygonClass =
            b.leftRepresentative.val.polygonClass + b.rightRepresentative.val.polygonClass ∧
          (retainedStageCorrection_nativeStrip G φ (b.frames hw) R hR C).energy =
            b.2.2.2.2.1.val.energy + b.2.2.2.2.2.val.energy := by
    have hExp : Tendsto (fun R : ℝ ↦ Real.exp (-(rate b * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (hRate b))
    have hSmall : ∀ᶠ R : ℝ in atTop, amplitude b * Real.exp (-(rate b * R)) < ρ := by
      have hLimit : Tendsto (fun R : ℝ ↦ amplitude b * Real.exp (-(rate b * R)))
          atTop (𝓝 0) := by simpa only [mul_zero] using hExp.const_mul (amplitude b)
      exact hLimit.eventually (gt_mem_nhds hρ)
    filter_upwards [hCorrections b, hSmall, eventually_ge_atTop (0 : ℝ),
      eventually_ge_atTop (b.frames hw).frames.start,
      eventually_retainedStageCorrection_nativeStrip_invariants G φ P
        b.leftRepresentative.val b.rightRepresentative.val b.1.property (b.frames hw),
      eventually_retainedStageCorrection_nativeStrip_nonstationary G φ P
        b.leftRepresentative.val b.rightRepresentative.val b.1.property (b.frames hw)
        (Or.inl b.leftRepresentative.property)] with R hC hSmallR hR₀ hStart hInvariant hMoving
    refine ⟨hStart, fun hR ↦ ?_⟩
    obtain ⟨C⟩ := hC hR
    have hExpCompare : Real.exp (-(rate b * R)) ≤ Real.exp (-(κ * R)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hκb b) hR₀))
    have hBound : ‖C.correction‖ ≤ A₀ * Real.exp (-(κ * R)) := calc
      ‖C.correction‖ ≤ amplitude b * Real.exp (-(rate b * R)) := C.correction_norm
      _ ≤ A₀ * Real.exp (-(rate b * R)) :=
        mul_le_mul_of_nonneg_right (hA₀b b) (Real.exp_nonneg _)
      _ ≤ A₀ * Real.exp (-(κ * R)) := mul_le_mul_of_nonneg_left hExpCompare hA₀.le
    let C' := C.withBounds (hM₀b b) (hρb b)
      (C.correction_norm.trans hSmallR.le) hBound
    obtain ⟨hClass, hEnergy⟩ := hInvariant hR C'
    refine ⟨C', hMoving hR C', hClass, ?_⟩
    exact hEnergy.trans (congrArg₂ (· + ·) b.leftRepresentative_energy b.rightRepresentative_energy)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  let N := max 1 T
  have hNT : T ≤ N := le_max_right _ _
  have hStart (b : Broken) : (b.frames hw).frames.start ≤ N := (hT N hNT b).1
  let C (b : Broken) (R : ℝ) (hR : N ≤ R) :
      RestoredStageCorrectionData ((b.frames hw).restored R ((hStart b).trans hR)) M₀ ρ κ A₀ :=
    Classical.choose ((hT R (hNT.trans hR) b).2 ((hStart b).trans hR))
  have hSpec (b : Broken) (R : ℝ) (hR : N ≤ R) :=
    Classical.choose_spec ((hT R (hNT.trans hR) b).2 ((hStart b).trans hR))
  exact ⟨{
    rate := κ
    rate_pos := hκ
    inverse_bound := M₀
    inverse_pos := hM₀
    source_radius := ρ
    source_pos := hρ
    amplitude := A₀
    amplitude_pos := hA₀
    neck := N
    neck_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    frames_start_le := hStart
    corrections := C
    nonstationary := fun b R hR ↦ (hSpec b R hR).1
    polygonClass := fun b R hR ↦ (hSpec b R hR).2.1
    energy := fun b R hR ↦ (hSpec b R hR).2.2 }⟩

end JainFirst.Pairwise.NativeRestoredStage

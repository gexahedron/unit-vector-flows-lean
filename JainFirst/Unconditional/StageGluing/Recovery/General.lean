module

public import JainFirst.Unconditional.StageGluing.Recovery.Pointwise
public import JainFirst.Unconditional.StageGluing.Recovery.Jets

/-!
# General correction families over the retained frames (no `proper`, no `hreg`)

Lane `rcs`, consult 024 (Q3): the collars will use a new neck-continuous ("coherent") correction family over the same
retained frames; it cannot be an `AllStageCorrectionFamily` (whose field `proper` pins the per-neck
`retainedCorrection`). This module provides the general wrapper the recovery properties are re-applied through.

* `PairCorrectionFamily W` — ONE retained framed family `W : RetainedFrames G φ hw u v` (any stage, `∅` included, any
  matching pair): constants, a threshold past `W.frames.start`, and for every `R ≥ threshold` a right inverse and a
  zero with `IsCorrection` and these constants. This is the shape a coherent family is constructed in (pair by pair,
  on a late ray).
* `StageCorrectionFamily P hw` — the complete carrier `AllStageBrokenConfigurations G φ P` with common constants and a
  common threshold over the literal retained frames `retainedFrames G φ hw b.left.val b.right.val`. `toPair` restricts
  it to one member; `exists_ofPairs` assembles pair families over a finite carrier into one, by restriction to a later
  common threshold, keeping the SAME inverses and zeros (only the numerical constants are relaxed).
* `AllStageCorrectionFamily.toGeneral` forgets `proper`; the published predicates of `Interfaces.lean` are exactly the
  general ones at `A.toGeneral` (`General.*_toGeneral`, all `Iff.rfl`).
* Actions 1–3 and 6 for every general family (`General.smoothRecoveryAt`, …, `General.physicalJetsAt`), from the
  supplied-zero theorems only (this module imports neither `Invariants.lean` nor the base-stage class/energy modules);
  classes, energies, nonstationarity and quotient points are in `GeneralInvariants.lean`.

None of the published recovery proofs uses `proper`: it is used only by `AllStageCorrectionFamily.commonCorrection`
and `allStageCorrectionFamily_correction_eq`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.Correction (IsCorrection)
open JainFirst.Unconditional.StageGluing.BaseCorrection
  (AllStageBrokenConfigurations exists_pos_le_of_finite exists_ge_of_finite)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance recoveryGeneralFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## One pair -/

/-- **A correction family of one retained framed family** `W` (any stage, `∅` included, any matching pair `(u, v)`):
a rate `κ > 0`, a right-inverse bound `M > 0`, a constant `C ≥ 0`, a radius `r > 0`, a threshold past the start of
`W`, and for every `R ≥ threshold` a right inverse and a zero of the literal restored-offset completed equation of
`W.restored R _` with `IsCorrection … M r (C e^{-κR})`. No relation to any other choice of corrections is required. -/
structure PairCorrectionFamily {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
    {input middle output : mixedStageChord G (P.data stage) stage}
    {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
    {δ : ℝ} {hw : StageWeight G φ P δ} (W : RetainedFrames G φ hw u v) where
  rate : ℝ
  rate_pos : 0 < rate
  inverseBound : ℝ
  inverseBound_pos : 0 < inverseBound
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  radius : ℝ
  radius_pos : 0 < radius
  threshold : ℝ
  frames_start_le : W.frames.start ≤ threshold
  inverse : ∀ (R : ℝ) (hR : threshold ≤ R),
    StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ (W.restored R (frames_start_le.trans hR)).nativeChart.planes 4
  correction : ∀ (R : ℝ) (hR : threshold ≤ R), StripW1p δ (W.restored R (frames_start_le.trans hR)).nativeChart.planes 4
  isCorrection : ∀ (R : ℝ) (hR : threshold ≤ R),
    IsCorrection (W.restored R (frames_start_le.trans hR)) inverseBound radius (constant * Real.exp (-(rate * R)))
      (inverse R hR) (correction R hR)

namespace PairCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {δ : ℝ} {hw : StageWeight G φ P δ} {W : RetainedFrames G φ hw u v}

/-- The restored preglue at `R ≥ threshold`. -/
abbrev preglue (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R) :=
  W.restored R (C.frames_start_le.trans hR)

/-- The zero lies in the coordinate region. -/
theorem correction_mem_region (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R) :
    C.correction R hR ∈ (C.preglue R hR).nativeChart.region :=
  (C.isCorrection R hR).2.2.2.2.1

/-- The zero solves the literal restored-offset completed equation. -/
theorem sectionMap_correction (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R) :
    (C.preglue R hR).nativeChart.sectionMap (C.correction R hR) = 0 :=
  (C.isCorrection R hR).2.2.2.2.2.2.1

/-- The exponential size bound. -/
theorem correction_norm_le (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R) :
    ‖C.correction R hR‖ ≤ C.constant * Real.exp (-(C.rate * R)) :=
  (C.isCorrection R hR).2.2.2.2.2.2.2.1

/-- **The literal native recovery** of the zero (`retainedFrames_nativeStrip`). -/
def nativeStrip (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R) : Strip (P.data stage) input output :=
  correctedNativeStrip W R (C.isCorrection R hR)

/-- Its map is literally the restored-offset map of the zero. -/
theorem nativeStrip_map (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R) :
    (C.nativeStrip R hR).map = (C.preglue R hR).nativeChart.map (C.correction R hR) := rfl

/-- Action 1 (smoothness of the literal map), for every `R ≥ threshold`. -/
theorem smooth (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
      (stripMap ((C.preglue R hR).nativeChart.map (C.correction R hR))) Floer.closedStrip :=
  isCorrection_smooth W R _ _ _ (C.isCorrection R hR)

/-- Action 2 (the original physical equation), for every `R ≥ threshold`. -/
theorem physicalEquation (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R) :
    ∀ z ∈ Floer.openStrip,
      stripResidual (P.data stage) ((C.preglue R hR).nativeChart.map (C.correction R hR)) z = 0 :=
  isCorrection_physicalEquation W R _ _ _ (C.isCorrection R hR)

/-- Action 3 (finite original energy), for every `R ≥ threshold`. -/
theorem finiteEnergy (C : PairCorrectionFamily W) (R : ℝ) (hR : C.threshold ≤ R) :
    IntegrableOn (stripDensity (P.data stage) ((C.preglue R hR).nativeChart.map (C.correction R hR)))
      Floer.openStrip :=
  isCorrection_finiteEnergy W R _ _ _ (C.isCorrection R hR)

/-- The zeros tend to zero along every cofinal sequence of neck lengths. -/
theorem tendsto_correction_norm (C : PairCorrectionFamily W) (length : ℕ → ℝ)
    (hLength : Tendsto length atTop atTop) (hNeck : ∀ n, C.threshold ≤ length n) :
    Tendsto (fun n ↦ ‖C.correction (length n) (hNeck n)‖) atTop (𝓝 0) := by
  have hExp₀ : Tendsto (fun R : ℝ ↦ Real.exp (-(C.rate * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop C.rate_pos)
  have hExp : Tendsto (fun R : ℝ ↦ C.constant * Real.exp (-(C.rate * R))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hExp₀.const_mul C.constant
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ C.correction_norm_le (length n) (hNeck n))
    (hExp.comp hLength)

/-- Action 6 (physical jets) for one pair: along every cofinal sequence of neck lengths `≥ threshold`, the two
translated recoveries converge to `u` and `v` in every chart derivative on compact closed-strip windows. -/
theorem smooth_shifted_convergence (C : PairCorrectionFamily W) (length : ℕ → ℝ)
    (hLength : Tendsto length atTop atTop) (hNeck : ∀ n, C.threshold ≤ length n) :
    (∀ y (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ Floer.closedStrip ∩ (stripMap u.map) ⁻¹' (extChartAt (sphereProductModel (Dart E)) y).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap
          ((C.nativeStrip (length n) (hNeck n)).longitudinalShift (-(length n))).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap u.map)
          Floer.closedStrip) atTop K) ∧
    (∀ y (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ Floer.closedStrip ∩ (stripMap v.map) ⁻¹' (extChartAt (sphereProductModel (Dart E)) y).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap
          ((C.nativeStrip (length n) (hNeck n)).longitudinalShift (length n)).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap v.map)
          Floer.closedStrip) atTop K) :=
  retainedZero_smooth_shifted_convergence G φ W length hLength
    (fun n ↦ C.frames_start_le.trans (hNeck n)) (fun n ↦ C.correction (length n) (hNeck n))
    (fun n ↦ C.correction_mem_region (length n) (hNeck n))
    (fun n ↦ C.sectionMap_correction (length n) (hNeck n))
    (C.tendsto_correction_norm length hLength hNeck)

end PairCorrectionFamily

/-! ## The complete carrier -/

/-- **A correction family on the complete carrier** over the literal retained frames: common constants, a common
threshold past every retained framed family `retainedFrames G φ hw b.left.val b.right.val`, and for every member `b`
and every `R ≥ threshold` a right inverse and a zero with `IsCorrection` and these constants. No `proper` field and no
regularity parameter: any such family (the published `allStageCorrectionFamily` through `toGeneral`, or a coherent
neck-continuous family) has the recovery properties. -/
structure StageCorrectionFamily {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ) where
  rate : ℝ
  rate_pos : 0 < rate
  inverseBound : ℝ
  inverseBound_pos : 0 < inverseBound
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  radius : ℝ
  radius_pos : 0 < radius
  threshold : ℝ
  frames_start_le : ∀ b : AllStageBrokenConfigurations G φ P,
    (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ threshold
  inverse : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : threshold ≤ R),
    StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p δ ((retainedFrames G φ hw b.left.val b.right.val).restored R
        ((frames_start_le b).trans hR)).nativeChart.planes 4
  correction : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : threshold ≤ R),
    StripW1p δ ((retainedFrames G φ hw b.left.val b.right.val).restored R
      ((frames_start_le b).trans hR)).nativeChart.planes 4
  isCorrection : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : threshold ≤ R),
    IsCorrection ((retainedFrames G φ hw b.left.val b.right.val).restored R ((frames_start_le b).trans hR))
      inverseBound radius (constant * Real.exp (-(rate * R))) (inverse b R hR) (correction b R hR)

namespace StageCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}

/-- The pair family of one member of the carrier (the same constants, threshold, inverses and zeros). -/
def toPair (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P) :
    PairCorrectionFamily (retainedFrames G φ hw b.left.val b.right.val) where
  rate := S.rate
  rate_pos := S.rate_pos
  inverseBound := S.inverseBound
  inverseBound_pos := S.inverseBound_pos
  constant := S.constant
  constant_nonneg := S.constant_nonneg
  radius := S.radius
  radius_pos := S.radius_pos
  threshold := S.threshold
  frames_start_le := S.frames_start_le b
  inverse := S.inverse b
  correction := S.correction b
  isCorrection := S.isCorrection b

@[simp] theorem toPair_threshold (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P) :
    (S.toPair b).threshold = S.threshold := rfl

@[simp] theorem toPair_correction (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : S.threshold ≤ R) : (S.toPair b).correction R hR = S.correction b R hR := rfl

@[simp] theorem toPair_inverse (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : S.threshold ≤ R) : (S.toPair b).inverse R hR = S.inverse b R hR := rfl

/-- The retained restored preglue of a member at `R ≥ threshold`. -/
abbrev preglue (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : S.threshold ≤ R) :=
  (retainedFrames G φ hw b.left.val b.right.val).restored R ((S.frames_start_le b).trans hR)

/-- **The literal native recovery** of the zero of a member. -/
def nativeStrip (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : S.threshold ≤ R) : Strip (P.data b.stage) b.input b.output :=
  correctedNativeStrip (retainedFrames G φ hw b.left.val b.right.val) R (S.isCorrection b R hR)

theorem nativeStrip_map (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : S.threshold ≤ R) :
    (S.nativeStrip b R hR).map = (S.preglue b R hR).nativeChart.map (S.correction b R hR) := rfl

@[simp] theorem toPair_nativeStrip (S : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : S.threshold ≤ R) : (S.toPair b).nativeStrip R hR = S.nativeStrip b R hR := rfl

/-- **Assembling pair families over a finite carrier**: for a correction family of every member's retained framed
family, one family on the complete carrier with common constants (the least rate and radius, the largest bound and
constant) and a later common threshold, whose inverses and zeros are literally those of the pair families. -/
theorem exists_ofPairs (hFin : Finite (AllStageBrokenConfigurations G φ P))
    (C : ∀ b : AllStageBrokenConfigurations G φ P,
      PairCorrectionFamily (retainedFrames G φ hw b.left.val b.right.val)) :
    ∃ S : StageCorrectionFamily P hw, (∀ b, (C b).threshold ≤ S.threshold) ∧
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : S.threshold ≤ R),
        ∃ h : (C b).threshold ≤ R, S.inverse b R hR = (C b).inverse R h ∧
          S.correction b R hR = (C b).correction R h := by
  have := hFin
  obtain ⟨κ₀, hκ₀, hκ₀b⟩ := exists_pos_le_of_finite (fun b ↦ (C b).rate) fun b ↦ (C b).rate_pos
  obtain ⟨r₀, hr₀, hr₀b⟩ := exists_pos_le_of_finite (fun b ↦ (C b).radius) fun b ↦ (C b).radius_pos
  obtain ⟨Mu, hMu⟩ := exists_ge_of_finite fun b ↦ (C b).inverseBound
  obtain ⟨Cu, hCu⟩ := exists_ge_of_finite fun b ↦ (C b).constant
  have hSmall : ∀ b, ∃ T₂ : ℝ, ∀ R : ℝ, T₂ ≤ R → (C b).constant * Real.exp (-((C b).rate * R)) ≤ r₀ := by
    intro b
    have hExp₀ : Tendsto (fun R : ℝ ↦ Real.exp (-((C b).rate * R))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (C b).rate_pos)
    have hLim : Tendsto (fun R : ℝ ↦ (C b).constant * Real.exp (-((C b).rate * R))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hExp₀.const_mul (C b).constant
    exact eventually_atTop.1 ((hLim.eventually (gt_mem_nhds hr₀)).mono fun _ h ↦ h.le)
  choose T₂ hT₂ using hSmall
  obtain ⟨Ru, hRu⟩ := exists_ge_of_finite fun b ↦ max (C b).threshold (max (T₂ b) 0)
  have hthr : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ), max Ru 0 ≤ R → (C b).threshold ≤ R := fun b R hR ↦
    (le_max_left _ _).trans ((hRu b).trans ((le_max_left _ _).trans hR))
  have hT₂R : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ), max Ru 0 ≤ R → T₂ b ≤ R := fun b R hR ↦
    (le_max_left _ _).trans ((le_max_right _ _).trans ((hRu b).trans ((le_max_left _ _).trans hR)))
  have hR0 : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ), max Ru 0 ≤ R → 0 ≤ R := fun b R hR ↦
    (le_max_right _ _).trans ((le_max_right _ _).trans ((hRu b).trans ((le_max_left _ _).trans hR)))
  have hstart : ∀ b : AllStageBrokenConfigurations G φ P,
      (retainedFrames G φ hw b.left.val b.right.val).frames.start ≤ max Ru 0 := fun b ↦
    (C b).frames_start_le.trans (hthr b _ le_rfl)
  have hIs : ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : max Ru 0 ≤ R),
      IsCorrection ((retainedFrames G φ hw b.left.val b.right.val).restored R ((hstart b).trans hR)) (max Mu 1) r₀
        (max Cu 0 * Real.exp (-(κ₀ * R))) ((C b).inverse R (hthr b R hR)) ((C b).correction R (hthr b R hR)) := by
    intro b R hR
    obtain ⟨hball, hDQ, hQ, -, hxR, hxQ, hx0, hxn, hxu⟩ := (C b).isCorrection R (hthr b R hR)
    refine ⟨(closedBall_subset_closedBall (hr₀b b)).trans hball, hDQ,
      hQ.trans ((hMu b).trans (le_max_left _ _)), ?_, hxR, hxQ, hx0, ?_,
      fun y hy hyQ hy0 ↦ hxu y (closedBall_subset_closedBall (hr₀b b) hy) hyQ hy0⟩
    · exact mem_closedBall_zero_iff.2 (hxn.trans (hT₂ b R (hT₂R b R hR)))
    · have hexp : Real.exp (-((C b).rate * R)) ≤ Real.exp (-(κ₀ * R)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (hκ₀b b) (hR0 b R hR)))
      calc ‖(C b).correction R (hthr b R hR)‖ ≤ (C b).constant * Real.exp (-((C b).rate * R)) := hxn
        _ ≤ max Cu 0 * Real.exp (-((C b).rate * R)) :=
            mul_le_mul_of_nonneg_right ((hCu b).trans (le_max_left _ _)) (Real.exp_nonneg _)
        _ ≤ max Cu 0 * Real.exp (-(κ₀ * R)) := mul_le_mul_of_nonneg_left hexp (le_max_right _ _)
  refine ⟨{
    rate := κ₀
    rate_pos := hκ₀
    inverseBound := max Mu 1
    inverseBound_pos := lt_of_lt_of_le one_pos (le_max_right _ _)
    constant := max Cu 0
    constant_nonneg := le_max_right _ _
    radius := r₀
    radius_pos := hr₀
    threshold := max Ru 0
    frames_start_le := hstart
    inverse := fun b R hR ↦ (C b).inverse R (hthr b R hR)
    correction := fun b R hR ↦ (C b).correction R (hthr b R hR)
    isCorrection := hIs }, fun b ↦ hthr b _ le_rfl, fun b R hR ↦ ⟨hthr b R hR, rfl, rfl⟩⟩

end StageCorrectionFamily

/-! ## The published family is an instance -/

namespace AllStageCorrectionFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  {hreg : AllStripsRegular G φ P hw}

/-- **The published family as a general family** (forgetting `proper`). -/
def toGeneral (A : AllStageCorrectionFamily P hw hreg) : StageCorrectionFamily P hw where
  rate := A.rate
  rate_pos := A.rate_pos
  inverseBound := A.inverseBound
  inverseBound_pos := A.inverseBound_pos
  constant := A.constant
  constant_nonneg := A.constant_nonneg
  radius := A.radius
  radius_pos := A.radius_pos
  threshold := A.threshold
  frames_start_le := A.frames_start_le
  inverse := A.inverse
  correction := A.correction
  isCorrection := A.isCorrection

@[simp] theorem toGeneral_rate (A : AllStageCorrectionFamily P hw hreg) : A.toGeneral.rate = A.rate := rfl

@[simp] theorem toGeneral_inverseBound (A : AllStageCorrectionFamily P hw hreg) :
    A.toGeneral.inverseBound = A.inverseBound := rfl

@[simp] theorem toGeneral_constant (A : AllStageCorrectionFamily P hw hreg) :
    A.toGeneral.constant = A.constant := rfl

@[simp] theorem toGeneral_radius (A : AllStageCorrectionFamily P hw hreg) : A.toGeneral.radius = A.radius := rfl

@[simp] theorem toGeneral_threshold (A : AllStageCorrectionFamily P hw hreg) :
    A.toGeneral.threshold = A.threshold := rfl

@[simp] theorem toGeneral_inverse (A : AllStageCorrectionFamily P hw hreg) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : A.threshold ≤ R) : A.toGeneral.inverse b R hR = A.inverse b R hR := rfl

@[simp] theorem toGeneral_correction (A : AllStageCorrectionFamily P hw hreg)
    (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.threshold ≤ R) :
    A.toGeneral.correction b R hR = A.correction b R hR := rfl

@[simp] theorem toGeneral_nativeStrip (A : AllStageCorrectionFamily P hw hreg)
    (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.threshold ≤ R) :
    A.toGeneral.nativeStrip b R hR = A.nativeStrip b R hR := rfl

end AllStageCorrectionFamily

/-! ## The six properties of a general family -/

namespace General

/-- Action 1 for a general family (same shape as `Recovery.SmoothRecoveryAt`). -/
def SmoothRecoveryAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    (S : StageCorrectionFamily P hw) : Prop :=
  ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : S.threshold ≤ R),
    (S.nativeStrip b R hR).map = (S.preglue b R hR).nativeChart.map (S.correction b R hR) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
        (stripMap ((S.preglue b R hR).nativeChart.map (S.correction b R hR))) Floer.closedStrip

/-- Action 2 for a general family. -/
def PhysicalEquationAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    (S : StageCorrectionFamily P hw) : Prop :=
  ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : S.threshold ≤ R), ∀ z ∈ Floer.openStrip,
    stripResidual (P.data b.stage) ((S.preglue b R hR).nativeChart.map (S.correction b R hR)) z = 0

/-- Action 3 for a general family. -/
def FiniteEnergyAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    (S : StageCorrectionFamily P hw) : Prop :=
  ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : S.threshold ≤ R),
    IntegrableOn (stripDensity (P.data b.stage) ((S.preglue b R hR).nativeChart.map (S.correction b R hR)))
      Floer.openStrip

/-- Action 4 for a general family: a later common neck. -/
def ClassAdditionAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    (S : StageCorrectionFamily P hw) : Prop :=
  ∃ N : ℝ, ∃ hN : S.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
    (S.nativeStrip b R (hN.trans hR)).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass

/-- Action 5 for a general family: exact energy addition past a later common neck, and the limit along every
cofinal filter of neck lengths `≥ threshold`. -/
def TotalEnergyAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    (S : StageCorrectionFamily P hw) : Prop :=
  (∃ N : ℝ, ∃ hN : S.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
    (S.nativeStrip b R (hN.trans hR)).energy = b.left.val.energy + b.right.val.energy) ∧
  ∀ (b : AllStageBrokenConfigurations G φ P) {ι : Type} {p : Filter ι} (length : ι → ℝ),
    Tendsto length p atTop → ∀ hNeck : ∀ i, S.threshold ≤ length i,
      Tendsto (fun i ↦ (S.nativeStrip b (length i) (hNeck i)).energy) p
        (𝓝 (b.left.val.energy + b.right.val.energy))

/-- Action 6 for a general family. -/
def PhysicalJetsAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    (S : StageCorrectionFamily P hw) : Prop :=
  ∀ (b : AllStageBrokenConfigurations G φ P) (length : ℕ → ℝ), Tendsto length atTop atTop →
    ∀ hNeck : ∀ n, S.threshold ≤ length n,
    (∀ y (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ Floer.closedStrip ∩ (stripMap b.left.val.map) ⁻¹' (extChartAt (sphereProductModel (Dart E)) y).source →
      ∀ k, TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap
          ((S.nativeStrip b (length n) (hNeck n)).longitudinalShift (-(length n))).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap b.left.val.map)
          Floer.closedStrip) atTop K) ∧
    (∀ y (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ Floer.closedStrip ∩ (stripMap b.right.val.map) ⁻¹' (extChartAt (sphereProductModel (Dart E)) y).source →
      ∀ k, TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap
          ((S.nativeStrip b (length n) (hNeck n)).longitudinalShift (length n)).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap b.right.val.map)
          Floer.closedStrip) atTop K)

/-- The six properties of a general family. -/
def RecoveryProperties {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    (S : StageCorrectionFamily P hw) : Prop :=
  SmoothRecoveryAt S ∧ PhysicalEquationAt S ∧ FiniteEnergyAt S ∧ ClassAdditionAt S ∧ TotalEnergyAt S ∧
    PhysicalJetsAt S

section Pointwise

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}

/-- **Action 1 for every general family.** -/
theorem smoothRecoveryAt (S : StageCorrectionFamily P hw) : SmoothRecoveryAt S :=
  fun b R hR ↦ ⟨rfl, (S.toPair b).smooth R hR⟩

/-- **Action 2 for every general family.** -/
theorem physicalEquationAt (S : StageCorrectionFamily P hw) : PhysicalEquationAt S :=
  fun b R hR ↦ (S.toPair b).physicalEquation R hR

/-- **Action 3 for every general family.** -/
theorem finiteEnergyAt (S : StageCorrectionFamily P hw) : FiniteEnergyAt S :=
  fun b R hR ↦ (S.toPair b).finiteEnergy R hR

/-- **Action 6 for every general family.** -/
theorem physicalJetsAt (S : StageCorrectionFamily P hw) : PhysicalJetsAt S :=
  fun b length hLength hNeck ↦ (S.toPair b).smooth_shifted_convergence length hLength hNeck

end Pointwise

/-! ## The published predicates are the general ones at `toGeneral` -/

section Bridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  {hreg : AllStripsRegular G φ P hw}

theorem smoothRecoveryAt_toGeneral (A : AllStageCorrectionFamily P hw hreg) :
    Recovery.SmoothRecoveryAt A ↔ SmoothRecoveryAt A.toGeneral := Iff.rfl

theorem physicalEquationAt_toGeneral (A : AllStageCorrectionFamily P hw hreg) :
    Recovery.PhysicalEquationAt A ↔ PhysicalEquationAt A.toGeneral := Iff.rfl

theorem finiteEnergyAt_toGeneral (A : AllStageCorrectionFamily P hw hreg) :
    Recovery.FiniteEnergyAt A ↔ FiniteEnergyAt A.toGeneral := Iff.rfl

theorem classAdditionAt_toGeneral (A : AllStageCorrectionFamily P hw hreg) :
    Recovery.ClassAdditionAt A ↔ ClassAdditionAt A.toGeneral := Iff.rfl

theorem totalEnergyAt_toGeneral (A : AllStageCorrectionFamily P hw hreg) :
    Recovery.TotalEnergyAt A ↔ TotalEnergyAt A.toGeneral := Iff.rfl

theorem physicalJetsAt_toGeneral (A : AllStageCorrectionFamily P hw hreg) :
    Recovery.PhysicalJetsAt A ↔ PhysicalJetsAt A.toGeneral := Iff.rfl

theorem recoveryProperties_toGeneral (A : AllStageCorrectionFamily P hw hreg) :
    Recovery.RecoveryProperties A ↔ RecoveryProperties A.toGeneral := Iff.rfl

end Bridge

end General

end JainFirst.Unconditional.StageGluing.Recovery

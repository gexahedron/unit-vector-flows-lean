module

public import JainFirst.Unconditional.StageCoherentCorrections.PairNewton
public import JainFirst.Unconditional.TrineCoherentCorrections.Newton

/-!
# Neck continuity of the carried zeros of one coherent member

Step 4(ii) of `strip-gluing--stage-coherent-corrections`, for one member `Mb : CoherentMember S C b`.

* `base_carried_continuousAt`: at every base neck `a ≥ N` of the ray, the zeros carried to the fixed twisted source at
  `a` by `carry S b a R = Θ_R ∘ g♯_{a,R}` are continuous at `R = a`. This is `continuousAt_symm_sliceZero`
  (`TrineCoherentCorrections/Newton.lean`, the contraction argument with a continuous parameter) with: the equation
  `f_R = V_R⁻¹ F_R` (target twist `literalTargetTwist`, an isometry), its derivative and the slice inverse conjugated
  by the same twist, the phase map pulled back to the fixed source (`phaseMap_dual_continuous`, surjective at the base:
  `phaseMap_surjective`), the readers of the gauges (`continuous_sourceEquiv_reader`, `continuous_ambient`), the Newton
  constants of the member, and the joint continuity of the pulled equation at (base, carried zero)
  (`continuousAt_pulledRestoredEquation` on the uniform cylinder). No continuity of the slice inverses, of the
  derivatives or of the slices is used.
* `continuousOn_ambientZero`: the zeros read in the fixed raw-jet completion after the inverse twist
  (`Θ_R⁻¹ x_{b,R}`) are continuous on the ray `R ≥ N` (the forward ambient readers of each base gauge).
* `continuous_carried`: at every base neck `a`, the carried zeros are continuous on the whole gauge neighbourhood of
  `a` intersected with `R ≥ N` (the inverse ambient readers of the gauge at `a`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Analysis
  JainFirst.Pairwise.OrdinaryStagePreglue
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageGluing.Frames JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
  JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.StripGluing (remainder)
open JainFirst.Unconditional.TrineCoherentCorrections (continuousAt_symm_sliceZero)
open JainFirst.Unconditional.StageGluing.Recovery (PairCorrectionFamily)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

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
  {S : AllStageTwistedSourceThreshold G φ hw} {C : AllStagePhysicalPhaseSlices G φ hw S}
  {b : AllStageBrokenConfigurations G φ P}

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "Y" => StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4
local notation "Jets" => Lp (Fibre × Fibre × Fibre) 4 (volume.restrict Floer.openStrip)
local notation "W" => allStageRetainedFrames G φ hw b
local notation "hW" => allStageRetainedFrames_neckContinuous G φ hw b
local notation "ι" => neckRayInclusion G φ (allStageRetainedFrames G φ hw b) (S.start_mem b)
local notation "Gg" a:max => S.weightedGauge b a
local notation "Src" a:max => StripW1p δ (twistedPlanes (allStageRetainedFrames G φ hw b)
  (neckRayInclusion G φ (allStageRetainedFrames G φ hw b) (S.start_mem b) a)) 4
local notation "Lit" R:max => StripW1p δ (literalPlanes (allStageRetainedFrames G φ hw b)
  (neckRayInclusion G φ (allStageRetainedFrames G φ hw b) (S.start_mem b) R)) 4
local notation "Rst" R:max => JainFirst.Unconditional.StageGluing.Frames.RetainedFrames.restored
  (allStageRetainedFrames G φ hw b) (Subtype.val R) (le_trans (S.start_mem b) (Subtype.property R))

/-- The inverse twist preserves the weighted norm. -/
theorem norm_literalSourceTwist_symm (R : NeckRay W) (y : StripW1p δ (literalPlanes W R) 4) :
    ‖(literalSourceTwist W R).symm y‖ = ‖y‖ := by
  have h := norm_literalSourceTwist W R ((literalSourceTwist W R).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem norm_literalTargetTwist_symm (R : NeckRay W) (y : Y) :
    ‖(literalTargetTwist W R).symm y‖ = ‖y‖ := by
  have h := norm_literalTargetTwist W R ((literalTargetTwist W R).symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- At the base the carry is the twist alone, so its inverse preserves the norm. -/
theorem norm_carry_base_symm (a : Ici S.start) (y : Lit a) :
    ‖(carry S b a ⟨a, (Gg a).base_mem⟩).symm y‖ = ‖y‖ := by
  rw [carry_symm_apply, (Gg a).sourceEquiv_base δ hw.1.le 4]
  exact norm_literalSourceTwist_symm _ y

namespace CoherentMember

variable (Mb : CoherentMember S C b)

local notation "N" => Mb.pair.threshold

/-! ## The base neck -/

section Base

variable (a : Ici S.start)

/-- The parameters near the base neck `a`: on the ray of the member and in the gauge neighbourhood of `a`. -/
def baseSet : Set (Ici S.start) := {R | N ≤ R.val} ∩ (Gg a).neighborhood

def baseNb (p : ↥(Mb.baseSet a)) : (Gg a).neighborhood := ⟨p.1, p.2.2⟩

theorem continuous_baseNb : Continuous (Mb.baseNb a) := continuous_subtype_val.subtype_mk _

/-- The carry from the base neck. -/
def baseG (p : ↥(Mb.baseSet a)) : Src a ≃L[ℝ] Lit p.1 := carry S b a (Mb.baseNb a p)

/-- Its reader in the fixed raw-jet completion. -/
def baseReader (p : ↥(Mb.baseSet a)) : Src a →L[ℝ] Jets :=
  (StripW1p δ (twistedPlanes W (ι p.1)) 4).subtypeL.comp
    (((Gg a).gauge (Mb.baseNb a p)).sourceEquiv δ hw.1.le 4).toContinuousLinearMap

theorem continuous_baseReader : Continuous (Mb.baseReader a) := by
  have h := ((Gg a).continuous_sourceEquiv_reader δ hw.1.le 4).comp (Mb.continuous_baseNb a)
  exact h

theorem norm_baseG (p : ↥(Mb.baseSet a)) (w : Src a) : ‖Mb.baseG a p w‖ = ‖Mb.baseReader a p w‖ :=
  norm_carry S b a (Mb.baseNb a p) w

theorem norm_baseG_symm_le (p : ↥(Mb.baseSet a)) :
    ‖((Mb.baseG a p).symm : Lit p.1 →L[ℝ] Src a)‖ ≤ ‖(Gg a).inverseAmbient 4 (Mb.baseNb a p)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have h := DFunLike.congr_fun ((Gg a).sourceEquiv_inverseAmbient (Mb.baseNb a p) δ hw.1.le 4)
    ((literalSourceTwist W (ι p.1)).symm v)
  change ((((Gg a).gauge (Mb.baseNb a p)).sourceEquiv δ hw.1.le 4).symm
      ((literalSourceTwist W (ι p.1)).symm v) : Jets) =
    (Gg a).inverseAmbient 4 (Mb.baseNb a p) (((literalSourceTwist W (ι p.1)).symm v : StripW1p δ
      (twistedPlanes W (ι p.1)) 4) : Jets) at h
  calc ‖((Mb.baseG a p).symm : Lit p.1 →L[ℝ] Src a) v‖
      = ‖((((Gg a).gauge (Mb.baseNb a p)).sourceEquiv δ hw.1.le 4).symm
          ((literalSourceTwist W (ι p.1)).symm v) : Jets)‖ := rfl
    _ = ‖(Gg a).inverseAmbient 4 (Mb.baseNb a p) (((literalSourceTwist W (ι p.1)).symm v :
          StripW1p δ (twistedPlanes W (ι p.1)) 4) : Jets)‖ := congrArg norm h
    _ ≤ ‖(Gg a).inverseAmbient 4 (Mb.baseNb a p)‖ *
          ‖(((literalSourceTwist W (ι p.1)).symm v : StripW1p δ (twistedPlanes W (ι p.1)) 4) : Jets)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖(Gg a).inverseAmbient 4 (Mb.baseNb a p)‖ * ‖v‖ := by
        congr 1
        exact norm_literalSourceTwist_symm (ι p.1) v

/-- The equation on the literal source, read through the target twist. -/
def baseSection (p : ↥(Mb.baseSet a)) (y : Lit p.1) : Y :=
  (literalTargetTwist W (ι p.1)).symm ((Rst p.1).nativeChart.sectionMap y)

def baseDeriv (p : ↥(Mb.baseSet a)) : Lit p.1 →L[ℝ] Y :=
  (literalTargetTwist W (ι p.1)).symm.toContinuousLinearMap.comp
    (fderiv ℝ (Rst p.1).nativeChart.sectionMap 0)

def baseQ (p : ↥(Mb.baseSet a)) : Y →L[ℝ] Lit p.1 :=
  (Mb.pair.inverse p.1.val p.2.1).comp (literalTargetTwist W (ι p.1)).toContinuousLinearMap

theorem baseQ_spec (p : ↥(Mb.baseSet a)) :
    (Mb.baseDeriv a p).comp (Mb.baseQ a p) = ContinuousLinearMap.id ℝ Y := by
  apply ContinuousLinearMap.ext
  intro y
  have h := DFunLike.congr_fun (Mb.pair.isCorrection p.1.val p.2.1).2.1 (literalTargetTwist W (ι p.1) y)
  change (literalTargetTwist W (ι p.1)).symm (fderiv ℝ (Rst p.1).nativeChart.sectionMap 0
    (Mb.pair.inverse p.1.val p.2.1 (literalTargetTwist W (ι p.1) y))) = y
  change fderiv ℝ (Rst p.1).nativeChart.sectionMap 0
    (Mb.pair.inverse p.1.val p.2.1 (literalTargetTwist W (ι p.1) y)) = literalTargetTwist W (ι p.1) y at h
  rw [h, ContinuousLinearEquiv.symm_apply_apply]

theorem baseQ_norm (p : ↥(Mb.baseSet a)) : ‖Mb.baseQ a p‖ ≤ Mb.pair.inverseBound := by
  refine ContinuousLinearMap.opNorm_le_bound _ Mb.pair.inverseBound_pos.le fun y ↦ ?_
  have hQ := (Mb.pair.isCorrection p.1.val p.2.1).2.2.1
  calc ‖Mb.baseQ a p y‖ = ‖Mb.pair.inverse p.1.val p.2.1 (literalTargetTwist W (ι p.1) y)‖ := rfl
    _ ≤ ‖Mb.pair.inverse p.1.val p.2.1‖ * ‖literalTargetTwist W (ι p.1) y‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ Mb.pair.inverseBound * ‖y‖ := by
        rw [norm_literalTargetTwist]
        exact mul_le_mul_of_nonneg_right hQ (norm_nonneg _)

theorem baseRemainder_eq (p : ↥(Mb.baseSet a)) (y : Lit p.1) :
    remainder (Mb.baseSection a p) (Mb.baseDeriv a p) y =
      (literalTargetTwist W (ι p.1)).symm
        (remainder (Rst p.1).nativeChart.sectionMap (fderiv ℝ (Rst p.1).nativeChart.sectionMap 0) y) := by
  simp only [remainder, baseSection, baseDeriv, map_sub, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  rfl

theorem baseQuadratic (p : ↥(Mb.baseSet a)) :
    ∀ u ∈ closedBall (0 : Lit p.1) Mb.pair.radius, ∀ v ∈ closedBall (0 : Lit p.1) Mb.pair.radius,
      ‖remainder (Mb.baseSection a p) (Mb.baseDeriv a p) u -
        remainder (Mb.baseSection a p) (Mb.baseDeriv a p) v‖ ≤
        Mb.newtonConstant * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  intro u hu v hv
  rw [Mb.baseRemainder_eq a p u, Mb.baseRemainder_eq a p v, ← map_sub, norm_literalTargetTwist_symm]
  exact Mb.quadratic p.1.val p.2.1 u hu v hv

/-- The two phase functionals pulled back to the fixed source at `a`. -/
def baseLambda (p : ↥(Mb.baseSet a)) : Src a →L[ℝ] ℝ × ℝ :=
  ((C.phaseMap b p.1).comp (literalSourceTwist W (ι p.1)).toContinuousLinearMap).comp
    (((Gg a).gauge (Mb.baseNb a p)).sourceEquiv δ hw.1.le 4).toContinuousLinearMap

theorem baseLambda_apply (p : ↥(Mb.baseSet a)) (w : Src a) :
    Mb.baseLambda a p w = C.phaseMap b p.1 (Mb.baseG a p w) := rfl

theorem continuous_baseLambda : Continuous (Mb.baseLambda a) := by
  have h := (C.phaseMap_dual_continuous b a).comp (Mb.continuous_baseNb a)
  exact h

theorem phaseMap_eq_zero_of_mem_slice (p : ↥(Mb.baseSet a)) (y : Lit p.1) (hy : y ∈ C.slice b p.1) :
    C.phaseMap b p.1 y = 0 :=
  LinearMap.mem_ker.mp ((C.phaseMap_ker b p.1).ge hy)

theorem baseLambda_symm_Q (p : ↥(Mb.baseSet a)) (y : Y) :
    Mb.baseLambda a p ((Mb.baseG a p).symm (Mb.baseQ a p y)) = 0 := by
  rw [baseLambda_apply, ContinuousLinearEquiv.apply_symm_apply]
  apply Mb.phaseMap_eq_zero_of_mem_slice a p
  exact (Mb.inverse_range p.1.val p.2.1).le ⟨literalTargetTwist W (ι p.1) y, rfl⟩

theorem baseG_mem_range (p : ↥(Mb.baseSet a)) (w : Src a) (hw0 : Mb.baseLambda a p w = 0) :
    Mb.baseG a p w ∈ (Mb.baseQ a p).range := by
  have hker : Mb.baseG a p w ∈ C.slice b p.1 := by
    rw [← C.phaseMap_ker b p.1]
    exact LinearMap.mem_ker.mpr hw0
  obtain ⟨y, hy⟩ := (Mb.inverse_range p.1.val p.2.1).symm.le hker
  refine ⟨(literalTargetTwist W (ι p.1)).symm y, ?_⟩
  change Mb.pair.inverse p.1.val p.2.1 (literalTargetTwist W (ι p.1) ((literalTargetTwist W (ι p.1)).symm y)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact hy

/-- The selected zero at the neck of `p`. -/
def baseZero (p : ↥(Mb.baseSet a)) : Lit p.1 := Mb.pair.correction p.1.val p.2.1

theorem baseZero_spec (p : ↥(Mb.baseSet a)) :
    Mb.baseZero a p ∈ closedBall (0 : Lit p.1) Mb.pair.radius ∧
      Mb.baseZero a p ∈ (Mb.baseQ a p).range ∧ Mb.baseSection a p (Mb.baseZero a p) = 0 := by
  obtain ⟨-, -, -, hball, -, hrange, hzero, -, -⟩ := Mb.pair.isCorrection p.1.val p.2.1
  refine ⟨hball, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hrange
    refine ⟨(literalTargetTwist W (ι p.1)).symm y, ?_⟩
    change Mb.pair.inverse p.1.val p.2.1
      (literalTargetTwist W (ι p.1) ((literalTargetTwist W (ι p.1)).symm y)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hy
  · change (literalTargetTwist W (ι p.1)).symm ((Rst p.1).nativeChart.sectionMap (Mb.baseZero a p)) = 0
    change (literalTargetTwist W (ι p.1)).symm
      ((Rst p.1).nativeChart.sectionMap (Mb.pair.correction p.1.val p.2.1)) = 0
    rw [hzero, map_zero]

theorem norm_baseZero_lt (p : ↥(Mb.baseSet a)) : ‖Mb.baseZero a p‖ < Mb.pair.radius :=
  lt_of_le_of_lt (Mb.pair.isCorrection p.1.val p.2.1).2.2.2.2.2.2.2.1 (Mb.bound_lt p.1.val p.2.1)

/-- The base point. -/
def basePoint (h₀ : N ≤ a.val) : ↥(Mb.baseSet a) := ⟨a, h₀, (Gg a).base_mem⟩

theorem baseLambda_surjective (h₀ : N ≤ a.val) :
    Function.Surjective (Mb.baseLambda a (Mb.basePoint a h₀)) := by
  intro v
  obtain ⟨u, hu⟩ := C.phaseMap_surjective b a (Mb.slice_neck_le.trans h₀) v
  refine ⟨(Mb.baseG a (Mb.basePoint a h₀)).symm u, ?_⟩
  rw [baseLambda_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact hu

/-- The map into the gauge neighbourhood of the original ray, where the equation continuity is stated. -/
def basePsi (q : ↥(Mb.baseSet a) × Src a) :
    (retainedTwistedSourceGauge G φ W hW (ι a)).neighborhood × Src a :=
  (originalGaugePoint G φ W hW (S.start_mem b) a (Mb.baseNb a q.1), q.2)

theorem continuous_basePsi : Continuous (Mb.basePsi a) := by
  have h1 : Continuous (fun R : (Gg a).neighborhood ↦ originalGaugePoint G φ W hW (S.start_mem b) a R) :=
    ((continuous_neckRayInclusion G φ W (S.start_mem b)).comp continuous_subtype_val).subtype_mk _
  exact ((h1.comp (Mb.continuous_baseNb a)).comp continuous_fst).prodMk continuous_snd

theorem baseSection_eq (q : ↥(Mb.baseSet a) × Src a) :
    Mb.baseSection a q.1 (Mb.baseG a q.1 q.2) =
      pulledRestoredEquation W (ι a) (retainedTwistedSourceGauge G φ W hW (ι a))
        (Mb.basePsi a q).1 (Mb.basePsi a q).2 := rfl

theorem base_equation_continuousAt (h₀ : N ≤ a.val) :
    ContinuousAt (fun q : ↥(Mb.baseSet a) × Src a ↦ Mb.baseSection a q.1 (Mb.baseG a q.1 q.2))
      (Mb.basePoint a h₀, (Mb.baseG a (Mb.basePoint a h₀)).symm (Mb.baseZero a (Mb.basePoint a h₀))) := by
  obtain ⟨U, hU, hBg, hCyl⟩ := Mb.cylinder (ι a)
  let p₀ := Mb.basePoint a h₀
  let x₀ : Src a := (Mb.baseG a p₀).symm (Mb.baseZero a p₀)
  have hc0 : 0 ≤ Mb.valueBound := (ContinuousLinearMap.opNorm_nonneg _).trans (Mb.value_le (ι a))
  have hx₀ : ‖x₀‖ = ‖Mb.baseZero a p₀‖ := norm_carry_base_symm a (Mb.baseZero a p₀)
  have hzr : ‖Mb.baseZero a p₀‖ < Mb.pair.radius := Mb.norm_baseZero_lt a p₀
  have hValue : ‖gaugedTwistedValue W (ι a) (retainedTwistedSourceGauge G φ W hW (ι a))
      (Mb.basePsi a (p₀, x₀)).1 x₀‖ < Mb.cylinderRadius := by
    have h := norm_gaugedTwistedValue_base_le φ W (ι a) (retainedTwistedSourceGauge G φ W hW (ι a))
      (Mb.value_le (ι a)) x₀
    refine lt_of_le_of_lt h (lt_of_le_of_lt ?_ Mb.value_small)
    rw [hx₀]
    exact mul_le_mul_of_nonneg_left hzr.le hc0
  have hState : ‖intoLiteral W (ι a) (retainedTwistedSourceGauge G φ W hW (ι a))
      (Mb.basePsi a (p₀, x₀)).1 x₀‖ < Mb.regionRadius := by
    have h : intoLiteral W (ι a) (retainedTwistedSourceGauge G φ W hW (ι a)) (Mb.basePsi a (p₀, x₀)).1 x₀ =
        Mb.baseZero a p₀ := (Mb.baseG a p₀).apply_symm_apply (Mb.baseZero a p₀)
    rw [h]
    exact hzr.trans Mb.radius_lt_region
  have hmain := continuousAt_pulledRestoredEquation φ W (ι a) (retainedTwistedSourceGauge G φ W hW (ι a)) hW
    hU Mb.cylinderRadius_pos hCyl Mb.region (Mb.basePsi a (p₀, x₀)).1 x₀ hBg hValue hState
  have hc := ContinuousAt.comp (f := Mb.basePsi a)
    (g := fun q : (retainedTwistedSourceGauge G φ W hW (ι a)).neighborhood × Src a ↦
      pulledRestoredEquation W (ι a) (retainedTwistedSourceGauge G φ W hW (ι a)) q.1 q.2)
    hmain (Mb.continuous_basePsi a).continuousAt
  exact hc.congr (Eventually.of_forall fun q ↦ (Mb.baseSection_eq a q).symm)

/-- **Continuity at the base neck.** -/
theorem base_carried_continuousAt (h₀ : N ≤ a.val) :
    ContinuousAt (fun p : ↥(Mb.baseSet a) ↦ (Mb.baseG a p).symm (Mb.baseZero a p)) (Mb.basePoint a h₀) := by
  have hinv : ∀ᶠ p in 𝓝 (Mb.basePoint a h₀),
      ‖((Mb.baseG a p).symm : Lit p.1 →L[ℝ] Src a)‖ ≤
        ‖(Gg a).inverseAmbient 4 (Mb.baseNb a (Mb.basePoint a h₀))‖ + 1 := by
    have hc := (((Gg a).continuous_ambient 4).2.comp (Mb.continuous_baseNb a)).norm.continuousAt
      (x := Mb.basePoint a h₀)
    filter_upwards [hc.eventually (gt_mem_nhds
      (lt_add_one ‖(Gg a).inverseAmbient 4 (Mb.baseNb a (Mb.basePoint a h₀))‖))] with p hp
    exact (Mb.norm_baseG_symm_le a p).trans hp.le
  exact continuousAt_symm_sliceZero (E := fun p : ↥(Mb.baseSet a) ↦ Lit p.1)
    (Mb.baseG a) (Mb.baseReader a) (Mb.norm_baseG a) (Mb.continuous_baseReader a).continuousAt hinv
    (Mb.baseSection a) (Mb.baseDeriv a) (Mb.baseQ a) (Mb.baseLambda a)
    Mb.pair.inverseBound_pos.le Mb.newtonConstant_nonneg (Mb.baseQ_spec a) (Mb.baseQ_norm a)
    (Mb.baseQuadratic a) Mb.small (Mb.baseLambda_symm_Q a) (Mb.baseG_mem_range a)
    (Mb.continuous_baseLambda a).continuousAt (Mb.baseLambda_surjective a h₀)
    (Mb.baseZero a) (Mb.baseZero_spec a) (Mb.norm_baseZero_lt a _) (Mb.base_equation_continuousAt a h₀)

end Base

/-! ## The zeros in the fixed raw-jet completion -/

/-- The zero of the member at `R ≥ N` after the inverse twist, read in the fixed raw-jet completion. -/
def ambientZero (R : Ici S.start) : Jets :=
  if h : N ≤ R.val then
    (((literalSourceTwist W (ι R)).symm (Mb.pair.correction R.val h) : StripW1p δ (twistedPlanes W (ι R)) 4) : Jets)
  else 0

theorem ambientZero_of_le (R : Ici S.start) (h : N ≤ R.val) :
    Mb.ambientZero R =
      (((literalSourceTwist W (ι R)).symm (Mb.pair.correction R.val h) : StripW1p δ (twistedPlanes W (ι R)) 4) :
        Jets) :=
  dite_eq_left h

theorem ambientZero_eq_forward (a : Ici S.start) (p : ↥(Mb.baseSet a)) :
    Mb.ambientZero p.1 = (Gg a).forwardAmbient 4 (Mb.baseNb a p)
      (((Mb.baseG a p).symm (Mb.baseZero a p) : Src a) : Jets) := by
  rw [Mb.ambientZero_of_le p.1 p.2.1]
  have h := DFunLike.congr_fun ((Gg a).sourceEquiv_forwardAmbient (Mb.baseNb a p) δ hw.1.le 4)
    ((Mb.baseG a p).symm (Mb.baseZero a p))
  change ((((Gg a).gauge (Mb.baseNb a p)).sourceEquiv δ hw.1.le 4 ((Mb.baseG a p).symm (Mb.baseZero a p)) :
      StripW1p δ (twistedPlanes W (ι p.1)) 4) : Jets) =
    (Gg a).forwardAmbient 4 (Mb.baseNb a p) (((Mb.baseG a p).symm (Mb.baseZero a p) : Src a) : Jets) at h
  rw [← h]
  congr 1
  change (literalSourceTwist W (ι p.1)).symm (Mb.baseZero a p) =
    ((Gg a).gauge (Mb.baseNb a p)).sourceEquiv δ hw.1.le 4 ((((Gg a).gauge (Mb.baseNb a p)).sourceEquiv δ hw.1.le 4).symm
      ((literalSourceTwist W (ι p.1)).symm (Mb.baseZero a p)))
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- At every base neck of the ray the ambient zeros are continuous within the ray. -/
theorem continuousWithinAt_ambientZero (a : Ici S.start) (h₀ : N ≤ a.val) :
    ContinuousWithinAt Mb.ambientZero {R | N ≤ R.val} a := by
  have hp := Mb.base_carried_continuousAt a h₀
  have h1 : ContinuousAt (fun p : ↥(Mb.baseSet a) ↦ (Gg a).forwardAmbient 4 (Mb.baseNb a p)
      (((Mb.baseG a p).symm (Mb.baseZero a p) : Src a) : Jets)) (Mb.basePoint a h₀) := by
    have hfw := (((Gg a).continuous_ambient 4).1.comp (Mb.continuous_baseNb a)).continuousAt
      (x := Mb.basePoint a h₀)
    have hv := continuous_subtype_val.continuousAt.comp hp
    exact hfw.clm_apply hv
  have h2 : ContinuousAt ((Mb.baseSet a).domRestrict Mb.ambientZero) (Mb.basePoint a h₀) :=
    h1.congr (Eventually.of_forall fun p ↦ (Mb.ambientZero_eq_forward a p).symm)
  have h3 : ContinuousWithinAt Mb.ambientZero (Mb.baseSet a) a :=
    (continuousWithinAt_iff_continuousAt_domRestrict _ (Mb.basePoint a h₀).2).mpr h2
  exact (continuousWithinAt_inter ((Gg a).isOpen_neighborhood.mem_nhds (Gg a).base_mem)).mp h3

theorem continuousOn_ambientZero : ContinuousOn Mb.ambientZero {R | N ≤ R.val} :=
  fun R hR ↦ Mb.continuousWithinAt_ambientZero R hR

/-- **The carried zeros are continuous on the whole gauge neighbourhood of every base neck** (intersected with the
ray of the member). -/
theorem continuous_carried (a : Ici S.start) :
    Continuous (fun R : {R : (Gg a).neighborhood // N ≤ R.val.val} ↦
      (carry S b a R.1).symm (Mb.pair.correction R.1.val.val R.2)) := by
  have hR : Continuous (fun R : {R : (Gg a).neighborhood // N ≤ R.val.val} ↦ Mb.ambientZero R.1.val) :=
    Mb.continuousOn_ambientZero.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun R ↦ R.2)
  have hinv : Continuous (fun R : {R : (Gg a).neighborhood // N ≤ R.val.val} ↦
      (Gg a).inverseAmbient 4 R.1) :=
    ((Gg a).continuous_ambient 4).2.comp continuous_subtype_val
  have hcomp := hinv.clm_apply hR
  refine continuous_induced_rng.2 (hcomp.congr fun R ↦ ?_)
  rw [Mb.ambientZero_of_le R.1.val R.2]
  have h := DFunLike.congr_fun ((Gg a).sourceEquiv_inverseAmbient R.1 δ hw.1.le 4)
    ((literalSourceTwist W (ι R.1.val)).symm (Mb.pair.correction R.1.val.val R.2))
  exact h.symm

end CoherentMember

end JainFirst.Unconditional.StageCoherentCorrections

/-- info: 'JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_carried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCoherentCorrections.CoherentMember.continuous_carried

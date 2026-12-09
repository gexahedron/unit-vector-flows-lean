module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWUniformFrames
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceMeasuredCentreProfile
public import JainFirst.Unconditional.DiscResidual.Pointwise
import all JainFirst.Unconditional.DiscResidual.Tame
import all JainFirst.Native.NativeDiscFacePreglueOrdinary
public import JainFirst.Pairwise.TrineKleinHilbertHeightStationary
public import JainFirst.Floer.ScaledStripData
import all JainFirst.Native.NativeDiscFacePreglueFibre
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore

/-! A common vanishing envelope in the actual measured target of the
same retained W over all original ordinary and local-S disc faces.
The exact centre map and physical equation readback stay attached. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology BigOperators

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 Floer.SplitProduct _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open DiscResidual

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {W : RetainedJointOriginalDiscW P δ}

local notation "OTag" => RetainedOrdinaryDiscTag P
local notation "TTag" => RetainedOriginalTrineDiscCarrier F aL

/-- The literal marked representative is holomorphic for its prescribed
original time-side value of the same selected datum. -/
private theorem retained_trine_original_fibreDisc_physicalHolomorphic (j : TTag) :
    (fibreDisc j.2.2).disc.IsHolomorphic
      ((F.data aL).complexStructure.freezeSmooth (sideTime j.2.1)) := by
  have hTime : sideTime j.2.1 = (if j.2.1 then 1 else 0) := rfl
  have hFreeze : (F.data aL).complexStructure.freezeSmooth (sideTime j.2.1) =
      triangleProductStructure := by
    apply SmoothAlmostComplexStructure.ext_almostComplexStructureAt
    intro p
    ext v
    change ((F.data aL).complexStructure.freezeSmooth (sideTime j.2.1)).almostComplexStructureAt p v =
      triangleProductStructure.almostComplexStructureAt p v
    rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    change ((F.data aL).complexStructure.freezeSmooth (sideTime j.2.1)).toEndomorphism p v =
      triangleProductStructure.toEndomorphism p v
    rw [(F.data aL).freezeSmooth_endomorphism,hTime,F.roundBoundary aL]
  rw [hFreeze]
  exact fibreDisc_holomorphic j.2.2

/-- The same explicit envelope in both branches, retaining the fixed
original exponential weight and the fixed original node. -/
def discFaceCentreError (C δ node ε : ℝ) : ℝ :=
  C * Real.exp (δ*(|node|+1/4)) * Real.sqrt ε

structure RetainedJointMeasuredDiscCentreProfile (W : RetainedJointOriginalDiscW P δ) where
  bound : ℝ
  bound_pos : 0 < bound
  tends_to_zero : ∀ node : ℝ, Tendsto (discFaceCentreError bound δ node) (𝓝[>] 0) (𝓝 0)
  ordinary : ∀ (j : OTag) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    let Q := W.ordinaryMeasured j.1 j.2 node ε hε
    Q.ActualCentreReadout ∧ ‖Q.equation 0‖ ≤ discFaceCentreError bound δ node ε
  localS : ∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
    Q.ActualCentreReadout ∧ ‖Q.equation 0‖ ≤ discFaceCentreError bound δ node ε

/-- The actual measured sections of the same retained frame family
have a common vanishing centre residual in their specified norm. -/
theorem RetainedJointOriginalUniformFrames.exists_joint_measured_disc_centre_profile
    (U : RetainedJointOriginalUniformFrames W) :
    Nonempty (RetainedJointMeasuredDiscCentreProfile W) := by
  classical
  have hFin (s : Finset E) : Finite (RetainedOrdinaryDiscCarrier P s) :=
    finite_retainedOrdinaryDiscCarrier P s
  have : Finite OTag := by unfold RetainedOrdinaryDiscTag; infer_instance
  let : Fintype OTag := Fintype.ofFinite OTag
  let : Finite TTag := W.trine_carrier_finite
  let : Fintype TTag := Fintype.ofFinite TTag
  have hOrd (j : OTag) := exists_residualNorm_le_profile
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate (fibreDisc j.2.2.2)
    (ordinaryFibreDisc_physicalHolomorphic j.2.2.2)
  have hTr (j : TTag) := exists_residualNorm_le_profile
    isSymplectic_trineProductForm.isNondegenerate (fibreDisc j.2.2)
    (retained_trine_original_fibreDisc_physicalHolomorphic j)
  choose KO hKO hOP using hOrd
  choose KT hKT hTP using hTr
  let SO := ∑ j : OTag, KO j
  let ST := ∑ j : TTag, KT j
  have hSO : 0 ≤ SO := Finset.sum_nonneg (fun j _ ↦ hKO j)
  have hST : 0 ≤ ST := Finset.sum_nonneg (fun j _ ↦ hKT j)
  let K := SO+ST+1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (add_nonneg hSO hST) zero_lt_one
  have hKOrd (j : OTag) : KO j ≤ K := by
    have hj : KO j ≤ SO := Finset.single_le_sum (fun i _ ↦ hKO i) (Finset.mem_univ j)
    dsimp only [K]
    linarith only [hj,hST]
  have hKTr (j : TTag) : KT j ≤ K := by
    have hj : KT j ≤ ST := Finset.single_le_sum (fun i _ ↦ hKT i) (Finset.mem_univ j)
    dsimp only [K]
    linarith only [hj,hSO]
  refine ⟨⟨(U.bound*K)*profileLpConst,mul_pos (mul_pos U.bound_pos hK) profileLpConst_pos,?_,?_,?_⟩⟩
  · intro node
    exact tendsto_mul_sqrt_nhdsGT_zero (((U.bound*K)*profileLpConst)*Real.exp (δ*(|node|+1/4)))
  · intro j node ε hε hε₁
    dsimp only
    let Q := W.ordinaryMeasured j.1 j.2 node ε hε
    have hFrame (z : ℝ × ℝ) (hz : z ∈ Floer.openStrip) :
        ‖Q.frame 0 z (stripResidual (P.data j.1) (Q.map 0) z)‖ ≤
          U.bound*residualNorm (P.data j.1) (Q.map 0) z := by
      simpa only [residualNorm,tameNorm,tameNormSq] using
        (U.ordinaryFrame j node ε hε 0 (Q.core_subset_region Q.zero_mem_core) z
          (Ioo_subset_Icc_self hz) (stripResidual (P.data j.1) (Q.map 0) z)).1
    have hNorm := Q.norm_equation_centre_le_actual_weighted_profile U.bound_pos.le (hKO j) hε₁ hFrame
      (hOP j node ε hε hε₁)
    refine ⟨Q.equation_centre_actual_readback,hNorm.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKOrd j) U.bound_pos.le)
          profileLpConst_pos.le) (Real.exp_nonneg _)) (Real.sqrt_nonneg _)
  · intro j node ε hε hε₁
    dsimp only
    let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
    have hFrame (z : ℝ × ℝ) (hz : z ∈ Floer.openStrip) :
        ‖Q.frame 0 z (stripResidual (F.data aL) (Q.map 0) z)‖ ≤
          U.bound*residualNorm (F.data aL) (Q.map 0) z := by
      simpa only [residualNorm,tameNorm,tameNormSq] using
        (U.trineFrame j node ε hε 0 (Q.core_subset_region Q.zero_mem_core) z
          (Ioo_subset_Icc_self hz) (stripResidual (F.data aL) (Q.map 0) z)).1
    have hNorm := Q.norm_equation_centre_le_actual_weighted_profile U.bound_pos.le (hKT j) hε₁ hFrame
      (hTP j node ε hε hε₁)
    refine ⟨Q.equation_centre_actual_readback,hNorm.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKTr j) U.bound_pos.le)
          profileLpConst_pos.le) (Real.exp_nonneg _)) (Real.sqrt_nonneg _)

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalUniformFrames.exists_joint_measured_disc_centre_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalUniformFrames.exists_joint_measured_disc_centre_profile

end JainFirst.Unconditional.DiscNonlinear

module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckFixedRecoveryPatch
public import JainFirst.Native.NativeDiscFacePreglueCutoff
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Exact old patch seam readback, on supplied genuine smooth arm
representatives. No component source lift or quantitative estimate is
inferred from the algebra. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer NativeInterface.V2 TrineFace JainFirst.Native.Gluing NativeDiscFacePreglue
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Sq" => ChordInterval × ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X₀" => StripW1p δ Q.native.chart.planes 4
local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

private theorem stripJet_mul_at_core {ξ : Point → E} {χ : Point → ℝ}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip) (hχ : ContDiff ℝ 1 χ)
    (δ : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) :
    stripJet δ (fun w ↦ χ w • ξ w) z =
      (χ z • (stripJet δ ξ z).1,
        χ z • (stripJet δ ξ z).2.1 + fderiv ℝ χ z (1, 0) • (stripJet δ ξ z).1,
        χ z • (stripJet δ ξ z).2.2 + fderiv ℝ χ z (0, 1) • (stripJet δ ξ z).1) := by
  have hd := fderivWithin_fun_smul (uniqueDiffOn_closedStrip z hz)
    (hχ.differentiable one_ne_zero z).differentiableWithinAt
    (hξ.differentiableOn one_ne_zero z hz)
  rw [(hχ.differentiable one_ne_zero z).fderivWithin (uniqueDiffOn_closedStrip z hz)] at hd
  simp only [stripJet,hd,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    Prod.smul_mk,smul_add,smul_smul]
  simp only [mul_comm]

/-- Lift the already strict raw multiplication formula into the same
pointwise source reader at a smooth represented arm. -/
theorem discSpliceSourceCut_readValue_of_core (c : DiscSpliceScalarCut) (b : X)
    (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hξjet : ((Q.sourceEquiv.symm b).val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ)
    {p : Point} (hp : p ∈ Floer.closedStrip) :
    Q.readValue (Q.discSpliceSourceCut c b) p = c.cutoff p • ξ p := by
  let b₀ : X₀ := Q.sourceEquiv.symm b
  let C := DiscSpliceCutoff.source δ Q.native.chart.planes c.cutoff c.smooth c.bound
  have hEq : Q.sourceEquiv.symm (Q.discSpliceSourceCut c b) = C b₀ := by
    change Q.sourceEquiv.symm (Q.sourceEquiv (C b₀)) = C b₀
    exact Q.sourceEquiv.symm_apply_apply _
  have hCut := DiscSpliceCutoff.source_ae δ Q.native.chart.planes c.cutoff c.smooth c.bound b₀
  have hRaw : ((C b₀).val : Point → E × E × E) =ᵐ[μ] stripJet δ (fun w ↦ c.cutoff w • ξ w) := by
    filter_upwards [hCut,hξjet,Floer.openStrip_ae] with z hz hξz hzo
    rw [show (C b₀).val z = _ from hz,show b₀.val z = _ from hξz]
    exact (stripJet_mul_at_core (hξ.of_le (by simp)) (c.smooth.of_le (by simp)) δ
      (Ioo_subset_Icc_self hzo)).symm
  change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (Q.discSpliceSourceCut c b)) p =
    c.cutoff p • ξ p
  rw [hEq]
  exact Q.native.tube.fullBoundedValue_smooth (fun w ↦ c.cutoff w • ξ w) (C b₀)
    (c.smooth.contDiffOn.smul hξ) hRaw hp

variable {E₀ E₁ N VS VD : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup VS] [NormedSpace ℝ VS] [NormedAddCommGroup VD] [NormedSpace ℝ VD]
  (evS : E₀ →L[ℝ] N) (evD : E₁ →L[ℝ] N)

local notation "B" => (nodeDifference evS evD).ker

/-- This is the literal defect of the original complementary patch, not a
new patch. Its actual partition identity at p is used only pointwise.
A_S/A_D and their original component readbacks are inputs.
The common vector comes only from the matched input state. -/
theorem discSpliceRecoveryDefect_at_literal_arms
    (cS cD : DiscSpliceScalarCut) (US : E₀ →L[ℝ] X) (UD : E₁ →L[ℝ] X)
    (J : N →L[ℝ] E) (l : E →L[ℝ] N) (hlJ : LeftInverse l J)
    (r : X →L[ℝ] N) (p : Point) (hp : p ∈ Floer.closedStrip)
    (hPartition : cS.cutoff p + cD.cutoff p = 1)
    (hr : ∀ w, r w = l (Q.readValue w p))
    (v : B) (ιS : N →L[ℝ] VS) (ιD : N →L[ℝ] VD)
    (fS : ℂ → VS) (fD : ℂ → VD) (AS : VS →L[ℝ] E) (AD : VD →L[ℝ] E)
    (hmeetS : fS 0 = ιS (discSpliceMatchedCommon evS evD v))
    (hmeetD : fD 1 = ιD (discSpliceMatchedCommon evS evD v))
    (ξS ξD : Point → E)
    (hξS : ContDiffOn ℝ ∞ ξS Floer.closedStrip)
    (hξD : ContDiffOn ℝ ∞ ξD Floer.closedStrip)
    (hSjet : ((Q.sourceEquiv.symm (US (discSpliceMatchedFst evS evD v))).val :
      Point → E × E × E) =ᵐ[μ] stripJet δ ξS)
    (hDjet : ((Q.sourceEquiv.symm (UD (discSpliceMatchedSnd evS evD v))).val :
      Point → E × E × E) =ᵐ[μ] stripJet δ ξD)
    (hSread : ξS p = AS (fS (sideCoordinate side node p)))
    (hDread : ξD p = AD (fD (discCoordinate side node ε p))) :
    let P := Q.discSpliceMeasuredPatch evS evD cS cD US UD
    let n := discSpliceMatchedCommon evS evD v
    (Q.discSpliceRecoveryDefect evS evD P r) v =
      cS.cutoff p • (l (J n - AS (ιS n)) -
        l (AS (fS (sideCoordinate side node p) - fS 0))) +
      cD.cutoff p • (l (J n - AD (ιD n)) -
        l (AD (fD (discCoordinate side node ε p) - fD 1))) := by
  let n := discSpliceMatchedCommon evS evD v
  let s := fS (sideCoordinate side node p)
  let d := fD (discCoordinate side node ε p)
  have hWeight : cS.cutoff p • n + cD.cutoff p • n = n := by
    rw [← add_smul,hPartition,one_smul]
  have hCutS := Q.discSpliceSourceCut_readValue_of_core cS
    (US (discSpliceMatchedFst evS evD v)) ξS hξS hSjet hp
  have hCutD := Q.discSpliceSourceCut_readValue_of_core cD
    (UD (discSpliceMatchedSnd evS evD v)) ξD hξD hDjet hp
  have hl (w₁ w₂ : X) : Q.readValue (w₁+w₂) p = Q.readValue w₁ p + Q.readValue w₂ p := by
    change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (w₁+w₂)) p =
      Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm w₁) p +
      Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm w₂) p
    rw [map_add,map_add,add_apply]
  have hS : n - l (AS s) = l (J n - AS (ιS n)) - l (AS (s - fS 0)) := by
    rw [show fS 0 = ιS n from hmeetS]
    simp only [map_sub,hlJ n]
    abel
  have hD : n - l (AD d) = l (J n - AD (ιD n)) - l (AD (d - fD 1)) := by
    rw [show fD 1 = ιD n from hmeetD]
    simp only [map_sub,hlJ n]
    abel
  change n - r ((Q.discSpliceMeasuredPatch evS evD cS cD US UD) v) = _
  rw [hr]
  change n - l (Q.readValue
      (Q.discSpliceSourceCut cS (US (discSpliceMatchedFst evS evD v)) +
        Q.discSpliceSourceCut cD (UD (discSpliceMatchedSnd evS evD v))) p) = _
  rw [hl,hCutS,hCutD,hSread,hDread]
  change n - l (cS.cutoff p • AS s + cD.cutoff p • AD d) = _
  calc
    _ = cS.cutoff p • (n - l (AS s)) + cD.cutoff p • (n - l (AD d)) := by
      symm
      calc
        _ = (cS.cutoff p • n + cD.cutoff p • n) -
          (cS.cutoff p • l (AS s) + cD.cutoff p • l (AD d)) := by
            simp only [smul_sub]
            abel
        _ = _ := by rw [hWeight,map_add,map_smul,map_smul]
    _ = _ := by rw [hS,hD]

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSpliceRecoveryDefect_at_literal_arms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSpliceRecoveryDefect_at_literal_arms

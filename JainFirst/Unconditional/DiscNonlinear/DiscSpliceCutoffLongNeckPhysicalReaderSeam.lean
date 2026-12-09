module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckSeamDefect
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPlateauChoice
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Conditional weighted readback for the literal old complementary splice.
The genuine physical disc reader retains its time and frame factors.
The disc arm needs genuine old raw jets only on the closed support of its
actual cut. A localized physical disc reader must be genuinely smooth on
the closed strip. No completed-source jet representation, old cut selection,
uniform estimate or inverse is constructed.

The checked PlateauChoice theorem supplies one explicit pair with the
multiplier identity and neighborhood-one property used below. Merely
importing that choice does not assert that an existing old patch chose it. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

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
theorem discSpliceSourceCut_readValue_of_physical_tsupport_core (c : DiscSpliceScalarCut) (b : X)
    (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hξjet : ∀ᵐ z ∂μ, z ∈ tsupport c.cutoff →
      ((Q.sourceEquiv.symm b).val : Point → E × E × E) z = stripJet δ ξ z)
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
    rw [show (C b₀).val z = _ from hz]
    have hProduct := stripJet_mul_at_core (hξ.of_le (by simp))
      (c.smooth.of_le (by simp)) δ (Ioo_subset_Icc_self hzo)
    by_cases hmem : z ∈ tsupport c.cutoff
    · rw [show b₀.val z = _ from hξz hmem]
      exact hProduct.symm
    · have hZero : c.cutoff z = 0 := by
        by_contra hn
        exact hmem (subset_closure hn)
      have hDZero : fderiv ℝ c.cutoff z = 0 :=
        fderiv_of_notMem_tsupport ℝ hmem
      rw [hProduct]
      simp only [hZero,hDZero,zero_apply,zero_smul,add_zero]
  change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (Q.discSpliceSourceCut c b)) p =
    c.cutoff p • ξ p
  rw [hEq]
  exact Q.native.tube.fullBoundedValue_smooth (fun w ↦ c.cutoff w • ξ w) (C b₀)
    (c.smooth.contDiffOn.smul hξ) hRaw hp

private theorem stripJet_eq_of_germ {ξ η : Point → E} {z : Point}
    (δ : ℝ) (h : ξ =ᶠ[𝓝 z] η) :
    stripJet δ ξ z = stripJet δ η z := by
  have hD : fderivWithin ℝ ξ Floer.closedStrip z =
      fderivWithin ℝ η Floer.closedStrip z :=
    h.fderivWithin_eq_of_nhds
  simp only [stripJet,h.self_of_nhds,hD]

/-- Only the localized reader is required to be smooth. Genuine old jets
of ψ are required on the whole closed support of c; this includes all
cut-derivative support. No old-D readback is needed where the cut vanishes.
The checked cut choice supplies hMultiply and hPlateau. -/
theorem discSpliceSourceCut_readValue_of_physical_localized_core
    (c : DiscSpliceScalarCut) (κ : Point → ℝ)
    (hMultiply : (fun z ↦ c.cutoff z * κ z) = c.cutoff)
    (hPlateau : ∀ z ∈ tsupport c.cutoff, ∀ᶠ w in 𝓝 z, κ w = 1)
    (b : X) (ψ : Point → E)
    (hLocalized : ContDiffOn ℝ ∞ (fun z ↦ κ z • ψ z) Floer.closedStrip)
    (hOldJets : ∀ᵐ z ∂μ, z ∈ tsupport c.cutoff →
      ((Q.sourceEquiv.symm b).val : Point → E × E × E) z = stripJet δ ψ z)
    {p : Point} (hp : p ∈ Floer.closedStrip) :
    Q.readValue (Q.discSpliceSourceCut c b) p = c.cutoff p • ψ p := by
  let η : Point → E := fun z ↦ κ z • ψ z
  have hηjet : ∀ᵐ z ∂μ, z ∈ tsupport c.cutoff →
      ((Q.sourceEquiv.symm b).val : Point → E × E × E) z = stripJet δ η z := by
    filter_upwards [hOldJets] with z hz hmem
    have hGerm : η =ᶠ[𝓝 z] ψ := by
      filter_upwards [hPlateau z hmem] with w hw
      simp only [η,hw,one_smul]
    exact (hz hmem).trans (stripJet_eq_of_germ δ hGerm).symm
  have hRead := Q.discSpliceSourceCut_readValue_of_physical_tsupport_core
    c b η hLocalized hηjet hp
  rw [hRead]
  change c.cutoff p • (κ p • ψ p) = c.cutoff p • ψ p
  rw [smul_smul,congrFun hMultiply p]

variable {E₀ E₁ N VS VD : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup VS] [NormedSpace ℝ VS] [NormedAddCommGroup VD] [NormedSpace ℝ VD]
  (evS : E₀ →L[ℝ] N) (evD : E₁ →L[ℝ] N)

local notation "B" => (nodeDifference evS evD).ker

/-- Exact defect of the original measured two-cut patch, with the
genuine physical disc reader Ψ left intact. Its time map, old inverse
frame and Q-zero frame may vary with the physical point. This does not
identify Ψ with a constant-fibre model or choose the old disc lift. -/
theorem discSpliceRecoveryDefect_at_literal_patch_of_physical_disc_core
    (cS cD : DiscSpliceScalarCut) (κ : Point → ℝ)
    (hMultiply : (fun z ↦ cD.cutoff z * κ z) = cD.cutoff)
    (hPlateau : ∀ z ∈ tsupport cD.cutoff, ∀ᶠ w in 𝓝 z, κ w = 1)
    (US : E₀ →L[ℝ] X) (UD : E₁ →L[ℝ] X)
    (J : N →L[ℝ] E) (l : E →L[ℝ] N) (hlJ : LeftInverse l J)
    (r : X →L[ℝ] N) (p : Point) (hp : p ∈ Floer.closedStrip)
    (hPartition : cS.cutoff p + cD.cutoff p = 1)
    (hr : ∀ w, r w = l (Q.readValue w p))
    (v : B) (ιS : N →L[ℝ] VS)
    (fS : ℂ → VS) (AS : VS →L[ℝ] E)
    (hmeetS : fS 0 = ιS (discSpliceMatchedCommon evS evD v))
    (ξS : Point → E) (hξS : ContDiffOn ℝ ∞ ξS Floer.closedStrip)
    (hSjet : ((Q.sourceEquiv.symm (US (discSpliceMatchedFst evS evD v))).val :
      Point → E × E × E) =ᵐ[μ] stripJet δ ξS)
    (hSread : ξS p = AS (fS (sideCoordinate side node p)))
    (Ψ : Point → E)
    (hDcore : ContDiffOn ℝ ∞ (fun z ↦ κ z • Ψ z) Floer.closedStrip)
    (hDjet : ∀ᵐ z ∂μ, z ∈ tsupport cD.cutoff →
      ((Q.sourceEquiv.symm (UD (discSpliceMatchedSnd evS evD v))).val :
        Point → E × E × E) z = stripJet δ Ψ z) :
    let P := Q.discSpliceMeasuredPatch evS evD cS cD US UD
    let n := discSpliceMatchedCommon evS evD v
    (Q.discSpliceRecoveryDefect evS evD P r) v =
      cS.cutoff p • (l (J n - AS (ιS n)) -
        l (AS (fS (sideCoordinate side node p) - fS 0))) +
      cD.cutoff p • (n - l (Ψ p)) := by
  let n := discSpliceMatchedCommon evS evD v
  let s := fS (sideCoordinate side node p)
  have hWeight : cS.cutoff p • n + cD.cutoff p • n = n := by
    rw [← add_smul,hPartition,one_smul]
  have hCutS := Q.discSpliceSourceCut_readValue_of_core cS
    (US (discSpliceMatchedFst evS evD v)) ξS hξS hSjet hp
  have hCutD := Q.discSpliceSourceCut_readValue_of_physical_localized_core cD κ
    hMultiply hPlateau (UD (discSpliceMatchedSnd evS evD v)) Ψ hDcore hDjet hp
  have hl (w₁ w₂ : X) : Q.readValue (w₁+w₂) p = Q.readValue w₁ p + Q.readValue w₂ p := by
    change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (w₁+w₂)) p =
      Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm w₁) p +
      Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm w₂) p
    rw [map_add,map_add,add_apply]
  have hS : n - l (AS s) = l (J n - AS (ιS n)) - l (AS (s - fS 0)) := by
    rw [show fS 0 = ιS n from hmeetS]
    simp only [map_sub,hlJ n]
    abel
  change n - r ((Q.discSpliceMeasuredPatch evS evD cS cD US UD) v) = _
  rw [hr]
  change n - l (Q.readValue
      (Q.discSpliceSourceCut cS (US (discSpliceMatchedFst evS evD v)) +
        Q.discSpliceSourceCut cD (UD (discSpliceMatchedSnd evS evD v))) p) = _
  rw [hl,hCutS,hCutD,hSread]
  change n - l (cS.cutoff p • AS s + cD.cutoff p • Ψ p) = _
  calc
    _ = cS.cutoff p • (n - l (AS s)) + cD.cutoff p • (n - l (Ψ p)) := by
      symm
      calc
        _ = (cS.cutoff p • n + cD.cutoff p • n) -
          (cS.cutoff p • l (AS s) + cD.cutoff p • l (Ψ p)) := by
            simp only [smul_sub]
            abel
        _ = _ := by rw [hWeight,map_add,map_smul,map_smul]
    _ = _ := by rw [hS]

/-- Recovering the older constant-AD right-hand side requires this actual
on-cut comparison. It is not inferred from smoothness, support, completion,
or the existence of the physical reader. When cD(p)=0 no comparison is used. -/
theorem discSplicePhysicalReader_term_eq_literal_model
    (cD : DiscSpliceScalarCut) (p : Point) (Ψ : Point → E)
    (J : N →L[ℝ] E) (l : E →L[ℝ] N) (hlJ : LeftInverse l J)
    (n : N) (ιD : N →L[ℝ] VD) (fD : ℂ → VD) (AD : VD →L[ℝ] E)
    (hmeetD : fD 1 = ιD n)
    (hOnCut : cD.cutoff p ≠ 0 →
      Ψ p = AD (fD (discCoordinate side node ε p))) :
    cD.cutoff p • (n - l (Ψ p)) =
      cD.cutoff p • (l (J n - AD (ιD n)) -
        l (AD (fD (discCoordinate side node ε p) - fD 1))) := by
  by_cases hZero : cD.cutoff p = 0
  · rw [hZero]
    simp only [zero_smul]
  · rw [hOnCut hZero]
    congr 1
    rw [hmeetD]
    simp only [map_sub,hlJ n]
    abel

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSpliceRecoveryDefect_at_literal_patch_of_physical_disc_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSpliceRecoveryDefect_at_literal_patch_of_physical_disc_core

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSplicePhysicalReader_term_eq_literal_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSplicePhysicalReader_term_eq_literal_model

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSpliceSourceCut_readValue_of_physical_localized_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSpliceSourceCut_readValue_of_physical_localized_core


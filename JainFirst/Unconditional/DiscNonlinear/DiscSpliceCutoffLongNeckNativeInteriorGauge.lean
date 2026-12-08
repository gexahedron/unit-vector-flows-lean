module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Recovery of one supplied finite coordinate on the literal old measured
row, with a smooth compactly supported interior correction. This does
not assert that a component splice is compatible with the recovery, that
its finite-rank derivative error is small, or that W′ exists. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeInterface.V2 TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
  (mem_stripW1p_of_hasCompactSupport uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Sq" => ChordInterval × ChordInterval

variable {L E H M : Type}
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X₀" => StripW1p δ Q.native.chart.planes 4
local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- Exact recovery on the original measured state space. The source lift
is zero at both boundary edges and has zero literal raw jet on the
exterior. Use the already checked ordinary frozen readout for J. -/
theorem exists_nativeMeasuredInteriorNodeGauge
    (J : L →L[ℝ] E) (hJ : Injective J)
    (U : Set Point) (hU : IsOpen U) (hUI : U ⊆ Floer.openStrip)
    (p : Point) (hp : p ∈ U) :
    ∃ (b : ContDiffBump p) (l : E →L[ℝ] L) (K : L →L[ℝ] X) (r : X →L[ℝ] L),
      closedBall p b.rOut ⊆ U ∧ LeftInverse l J ∧
      (∀ u, r u = l (Q.readValue u p)) ∧
      r.comp K = ContinuousLinearMap.id ℝ L ∧
      (∀ n z, z ∈ Floer.closedStrip → Q.readValue (K n) z = b z • J n) ∧
      (∀ n s, Q.readValue (K n) (s,0) = 0 ∧ Q.readValue (K n) (s,1) = 0) ∧
      (∀ n, ((Q.sourceEquiv.symm (K n)).val : Point → E × E × E) =ᵐ[μ] fun z ↦
        stripJet δ (fun w : Point ↦ b w • J n) z) ∧
      ∀ n z, z ∉ U → stripJet δ (fun w : Point ↦ b w • J n) z = 0 := by
  obtain ⟨d,hd,hBall⟩ := Metric.isOpen_iff.1 hU p hp
  let b : ContDiffBump p := ⟨d / 4,d / 2,by positivity,by linarith⟩
  have hbU : closedBall p b.rOut ⊆ U :=
    (Metric.closedBall_subset_ball (show b.rOut < d from half_lt_self hd)).trans hBall
  let ξ (n : L) (z : Point) : E := b z • J n
  have hξ (n : L) : ContDiff ℝ ∞ (ξ n) := b.contDiff.smul contDiff_const
  have hSupp (n : L) : tsupport (ξ n) ⊆ U := by
    have hbTs : tsupport (b : Point → ℝ) ⊆ U := by
      rw [b.tsupport_eq]
      exact hbU
    exact (tsupport_smul_subset_left (b : Point → ℝ) (fun _ : Point ↦ J n)).trans hbTs
  have hZero (n : L) (s : ℝ) : ξ n (s,0) = 0 ∧ ξ n (s,1) = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h ↦ (hUI (hSupp n h)).1.false),
      image_eq_zero_of_notMem_tsupport (fun h ↦ (hUI (hSupp n h)).2.false)⟩
  have hMake (n : L) : ∃ v : X₀, (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ (ξ n) := by
    obtain ⟨v,hv,_⟩ := mem_stripW1p_of_hasCompactSupport δ Q.native.chart.planes
      (hξ n).contDiffOn b.hasCompactSupport.smul_right (fun s ↦ by
        rw [(hZero n s).1,(hZero n s).2]
        exact ⟨(Q.native.chart.planes false s).zero_mem,(Q.native.chart.planes true s).zero_mem⟩)
    exact ⟨v,hv⟩
  choose k hk using hMake
  let kLin : L →ₗ[ℝ] X₀ :=
    { toFun := k
      map_add' := by
        intro v w
        have he : ξ (v+w) = ξ v + ξ w := by
          funext z
          simp only [ξ,Pi.add_apply,map_add,smul_add]
        apply Subtype.ext
        apply Lp.ext
        filter_upwards [hk (v+w),hk v,hk w,Lp.coeFn_add (k v).val (k w).val,openStrip_ae]
          with z h₁ h₂ h₃ h₄ hz
        change ((k (v+w)).val : Point → E × E × E) z =
          ((k v).val + (k w).val : Lp (E × E × E) 4 μ) z
        rw [h₁,h₄,Pi.add_apply,h₂,h₃,he]
        have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
        have hdv := (hξ v).contDiffOn.differentiableOn (by simp) z hc
        have hdw := (hξ w).contDiffOn.differentiableOn (by simp) z hc
        simp only [stripJet, fderivWithin_add (uniqueDiffOn_closedStrip z hc) hdv hdw,
          Pi.add_apply, add_apply, Prod.smul_mk, smul_add, Prod.mk_add_mk]
      map_smul' := by
        intro a v
        have he : ξ (a • v) = a • ξ v := by
          funext z
          simp only [ξ,Pi.smul_apply,J.map_smul,smul_smul,mul_comm]
        apply Subtype.ext
        apply Lp.ext
        filter_upwards [hk (a • v),hk v,Lp.coeFn_smul a (k v).val,openStrip_ae]
          with z h₁ h₂ h₃ hz
        change ((k (a • v)).val : Point → E × E × E) z =
          (a • (k v).val : Lp (E × E × E) 4 μ) z
        rw [h₁,h₃,Pi.smul_apply,h₂,he]
        have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
        have hdv := (hξ v).contDiffOn.differentiableOn (by simp) z hc
        rw [stripJet, stripJet, fderivWithin_const_smul (uniqueDiffOn_closedStrip z hc) hdv]
        simp only [Pi.smul_apply, smul_apply, Prod.smul_mk, smul_smul, mul_comm] }
  let kCLM : L →L[ℝ] X₀ :=
    ⟨kLin,kLin.continuous_of_finiteDimensional⟩
  let K : L →L[ℝ] X := Q.sourceEquiv.toContinuousLinearMap.comp kCLM
  obtain ⟨lRaw,hlRaw⟩ := LinearMap.exists_leftInverse_of_injective J.toLinearMap
    (LinearMap.ker_eq_bot.mpr hJ)
  let l : E →L[ℝ] L :=
    ⟨lRaw,lRaw.continuous_of_finiteDimensional⟩
  have hl : LeftInverse l J := fun n ↦ DFunLike.congr_fun hlRaw n
  let r : X →L[ℝ] L :=
    l.comp ((BoundedContinuousFunction.evalCLM ℝ p).comp
      (Q.native.tube.fullBoundedValue.comp Q.sourceEquiv.symm.toContinuousLinearMap))
  have hr (u : X) : r u = l (Q.readValue u p) := rfl
  have hK₀ (n : L) : Q.sourceEquiv.symm (K n) = k n :=
    Q.sourceEquiv.symm_apply_apply (k n)
  have hRead (n : L) (z : Point) (hz : z ∈ Floer.closedStrip) :
      Q.readValue (K n) z = b z • J n := by
    change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (K n)) z = ξ n z
    rw [hK₀]
    exact Q.native.tube.fullBoundedValue_smooth (ξ n) (k n) (hξ n).contDiffOn (hk n) hz
  have hId : r.comp K = ContinuousLinearMap.id ℝ L := by
    ext n
    change r (K n) = n
    rw [hr, hRead n p (Ioo_subset_Icc_self (hUI hp)),
      b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),one_smul]
    exact hl n
  refine ⟨b,l,K,r,hbU,hl,hr,hId,hRead,?_,?_,?_⟩
  · intro n s
    have h0 : (s,(0 : ℝ)) ∈ Floer.closedStrip := by norm_num [Floer.closedStrip]
    have h1 : (s,(1 : ℝ)) ∈ Floer.closedStrip := by norm_num [Floer.closedStrip]
    rw [hRead n _ h0,hRead n _ h1]
    exact hZero n s
  · intro n
    rw [hK₀]
    exact hk n
  · intro n z hz
    have hE : ξ n =ᶠ[𝓝 z] (0 : Point → E) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hz' ↦ hz (hSupp n hz'))
    have hD : fderivWithin ℝ (ξ n) Floer.closedStrip z = 0 := by
      rw [(hE.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hE.self_of_nhds]
      exact fderivWithin_const_apply _
    change Real.exp (δ * |z.1|) • (ξ n z,
      fderivWithin ℝ (ξ n) Floer.closedStrip z (1,0),
      fderivWithin ℝ (ξ n) Floer.closedStrip z (0,1)) = 0
    have hv : ξ n z = 0 := hE.self_of_nhds
    rw [hv,hD]
    exact smul_zero _

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_nativeMeasuredInteriorNodeGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_nativeMeasuredInteriorNodeGauge

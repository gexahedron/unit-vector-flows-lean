module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Realize the moving columns of a compact marked cutoff in the unchanged
measured native trace source. No joint family, inverse, or uniform norm is
asserted. -/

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
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X₀" => StripW1p δ Q.native.chart.planes 4
local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- Admit the actual cutoff times the supplied moving nodal axes on one
original retained measured row. Only the attaching trace on the support
is used; the opposing edge is disjoint from that support. This produces a
continuous linear lift (rather than assuming it) in the original source.
The two cores here are the linear generator cores, not the nonlinear
chart core. -/
theorem exists_nativeMeasuredMarkedColumns_mem_traceCore
    (U : Point → L →L[ℝ] E) (κ : Point → ℝ)
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hU : ∀ n : L, ContDiffOn ℝ ∞ (fun z : Point ↦ U z n) Floer.closedStrip)
    (hAttach : ∀ (t : ℝ) (n : L),
      (t, if side then (1 : ℝ) else 0) ∈ tsupport κ →
      U (t, if side then (1 : ℝ) else 0) n ∈ Q.native.chart.planes side t)
    (hOpp : ∀ t : ℝ, (t, if side then (0 : ℝ) else 1) ∉ tsupport κ) :
    let ξ (n : L) (z : Point) := κ z • U z n
    ∃ Lmark : L →L[ℝ] X, ∀ n : L,
      (Q.sourceEquiv.symm (Lmark n)).val ∈ stripCore δ Q.native.chart.planes 4 ∧
      (Lmark n).val ∈ conformalEncodedCore (faceSqrtFactor side node ε) δ Q.native.chart.planes ∧
      ((Q.sourceEquiv.symm (Lmark n)).val : Point → E × E × E) =ᵐ[μ] stripJet δ (ξ n) ∧
      (∀ z ∈ Floer.closedStrip, Q.readValue (Lmark n) z = ξ n z) ∧
      (∀ z ∈ Floer.closedStrip,
        (Q.frame (0 : X) z).symm (Q.readValue (Lmark n) z) =
          κ z • (Q.frame (0 : X) z).symm (U z n)) ∧
      (∀ t : ℝ, Q.readValue (Lmark n) (t,0) ∈ Q.native.chart.planes false t ∧
        Q.readValue (Lmark n) (t,1) ∈ Q.native.chart.planes true t) ∧
      (∀ t : ℝ, Q.readValue (Lmark n) (t, if side then (0 : ℝ) else 1) = 0) ∧
      (∀ z ∈ Floer.closedStrip, z ∉ tsupport κ → Q.readValue (Lmark n) z = 0) ∧
      ∀ z, z ∉ tsupport κ → stripJet δ (ξ n) z = 0 := by
  let ξ (n : L) (z : Point) : E := κ z • U z n
  have hξ (n : L) : ContDiffOn ℝ ∞ (ξ n) Floer.closedStrip :=
    hκ.contDiffOn.smul (hU n)
  have hc (n : L) : HasCompactSupport (ξ n) := hκc.smul_right
  have hSupp (n : L) : tsupport (ξ n) ⊆ tsupport κ :=
    tsupport_smul_subset_left κ (fun z ↦ U z n)
  have hAway (n : L) (z : Point) (hz : z ∉ tsupport κ) : ξ n =ᶠ[𝓝 z] (0 : Point → E) :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hz (hSupp n h))
  have hAttTrace (n : L) (t : ℝ) :
      ξ n (t, if side then (1 : ℝ) else 0) ∈ Q.native.chart.planes side t := by
    by_cases h : (t, if side then (1 : ℝ) else 0) ∈ tsupport κ
    · exact (Q.native.chart.planes side t).smul_mem _ (hAttach t n h)
    · have hzero : κ (t, if side then (1 : ℝ) else 0) = 0 :=
        image_eq_zero_of_notMem_tsupport h
      simpa only [ξ,hzero,zero_smul] using (Q.native.chart.planes side t).zero_mem
  have hOppZero (n : L) (t : ℝ) : ξ n (t, if side then (0 : ℝ) else 1) = 0 :=
    (hAway n _ (hOpp t)).self_of_nhds
  have hTr (n : L) (t : ℝ) :
      ξ n (t,0) ∈ Q.native.chart.planes false t ∧
        ξ n (t,1) ∈ Q.native.chart.planes true t := by
    cases side
    · refine ⟨hAttTrace n t, ?_⟩
      have hzero : ξ n (t,1) = 0 := hOppZero n t
      rw [hzero]
      exact (Q.native.chart.planes true t).zero_mem
    · refine ⟨?_, hAttTrace n t⟩
      have hzero : ξ n (t,0) = 0 := hOppZero n t
      rw [hzero]
      exact (Q.native.chart.planes false t).zero_mem
  have hMake (n : L) : ∃ v : X₀,
      (v.val : Point → E × E × E) =ᵐ[μ] stripJet δ (ξ n) ∧
      v.val ∈ stripCore δ Q.native.chart.planes 4 :=
    mem_stripW1p_of_hasCompactSupport δ Q.native.chart.planes (hξ n) (hc n) (hTr n)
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
        filter_upwards [(hk (v+w)).1,(hk v).1,(hk w).1,Lp.coeFn_add (k v).val (k w).val,openStrip_ae]
          with z h₁ h₂ h₃ h₄ hz
        change ((k (v+w)).val : Point → E × E × E) z =
          ((k v).val + (k w).val : Lp (E × E × E) 4 μ) z
        rw [h₁,h₄,Pi.add_apply,h₂,h₃,he]
        have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
        have hdv := (hξ v).differentiableOn (by simp) z hc
        have hdw := (hξ w).differentiableOn (by simp) z hc
        simp only [stripJet, fderivWithin_add (uniqueDiffOn_closedStrip z hc) hdv hdw,
          Pi.add_apply, add_apply, Prod.smul_mk, smul_add, Prod.mk_add_mk]
      map_smul' := by
        intro a v
        have he : ξ (a • v) = a • ξ v := by
          funext z
          simp only [ξ,Pi.smul_apply,map_smul,smul_smul,mul_comm]
        apply Subtype.ext
        apply Lp.ext
        filter_upwards [(hk (a • v)).1,(hk v).1,Lp.coeFn_smul a (k v).val,openStrip_ae]
          with z h₁ h₂ h₃ hz
        change ((k (a • v)).val : Point → E × E × E) z =
          (a • (k v).val : Lp (E × E × E) 4 μ) z
        rw [h₁,h₃,Pi.smul_apply,h₂,he]
        have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
        have hdv := (hξ v).differentiableOn (by simp) z hc
        rw [stripJet, stripJet, fderivWithin_const_smul (uniqueDiffOn_closedStrip z hc) hdv]
        simp only [Pi.smul_apply, smul_apply, Prod.smul_mk, smul_smul, mul_comm] }
  let kCLM : L →L[ℝ] X₀ :=
    ⟨kLin,kLin.continuous_of_finiteDimensional⟩
  let lift : L →L[ℝ] X := Q.sourceEquiv.toContinuousLinearMap.comp kCLM
  have hLift₀ (n : L) : Q.sourceEquiv.symm (lift n) = k n :=
    Q.sourceEquiv.symm_apply_apply (k n)
  have hEncoded (n : L) :
      ((lift n).val : Point → E × E × E) =ᵐ[μ] fun z ↦
        faceJetDiagonal (faceSqrtFactor side node ε z) (stripJet δ (ξ n) z) := by
    change ((Q.sourceEquiv (k n)).val : Point → E × E × E) =ᵐ[μ] _
    have hTransport :
        ((Q.sourceEquiv (k n)).val : Point → E × E × E) =ᵐ[μ] fun z ↦
          faceJetDiagonal (faceSqrtFactor side node ε z) ((k n).val z) :=
      faceConformalSourceEquiv_ae side node Q.scale_pos δ Q.native.chart.planes (k n)
    filter_upwards [hTransport,(hk n).1] with z h₁ h₂
    exact h₁.trans (congrArg (faceJetDiagonal (faceSqrtFactor side node ε z)) h₂)
  have hRead (n : L) (z : Point) (hz : z ∈ Floer.closedStrip) :
      Q.readValue (lift n) z = ξ n z := by
    change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm (lift n)) z = ξ n z
    rw [hLift₀]
    exact Q.native.tube.fullBoundedValue_smooth (ξ n) (k n) (hξ n) (hk n).1 hz
  have hLower (t : ℝ) : (t, (0 : ℝ)) ∈ Floer.closedStrip := by
    norm_num [Floer.closedStrip]
  have hUpper (t : ℝ) : (t, (1 : ℝ)) ∈ Floer.closedStrip := by
    norm_num [Floer.closedStrip]
  refine ⟨lift, fun n ↦ ⟨?_,?_,?_,hRead n,?_,?_,?_,?_,?_⟩⟩
  · rw [hLift₀]
    exact (hk n).2
  · exact ⟨ξ n,hξ n,hc n,hTr n,hEncoded n⟩
  · rw [hLift₀]
    exact (hk n).1
  · intro z hz
    rw [hRead n z hz]
    simp only [ξ,map_smul]
  · intro t
    rw [hRead n _ (hLower t),hRead n _ (hUpper t)]
    exact hTr n t
  · intro t
    have hz : (t, if side then (0 : ℝ) else 1) ∈ Floer.closedStrip := by
      cases side
      · exact hUpper t
      · exact hLower t
    exact (hRead n _ hz).trans (hOppZero n t)
  · intro z hz ha
    exact (hRead n z hz).trans (hAway n z ha).self_of_nhds
  · intro z hz
    have hE := hAway n z hz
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

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_nativeMeasuredMarkedColumns_mem_traceCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_nativeMeasuredMarkedColumns_mem_traceCore

module

public import JainFirst.Floer.GraphConstantDiscEvaluationInverse
public import JainFirst.Floer.RoundDiscMarkedPairedZeroChart
import all JainFirst.Floer.GraphConstantDiscEvaluationInverse
import all JainFirst.Floer.GraphConstantDiscEvaluationKernel
import all JainFirst.Floer.GraphDiscCoefficientResidual
import all JainFirst.Floer.GraphConstantDiscLinearization
import all JainFirst.Floer.RoundDiscMarkedPairedZeroChart
import all JainFirst.Floer.GraphConstantDiscTube
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Actual nonlinear constant-disc zero charts

The inverse function theorem is applied to the original completed
nonlinear residual together with its actual marked trace. Its kernel
coordinates have already been proved to be literal constant jets. Local
injectivity then proves that every nearby weak zero is precisely its
constant jet, without assuming weak-zero elliptic recovery.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup C] [NormedSpace ℂ C] [CompleteSpace C]
  [FiniteDimensional ℝ C] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "K" => closedBall (0 : ℂ) 1
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "P₀" => graphDiscPiPlanes (fun _ : ι ↦ roundDiscConstantPlanes)
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) (fun _ : ℂ ↦ P)

/-- The actual nonlinear constant-disc zero fibre has its physical marked
value as a local coordinate. Every nearby zero is exactly the inserted
constant jet. The chart can be restricted inside any prescribed original
tube neighbourhood. -/
theorem exists_graphConstantDiscMarkedZeroChart (e : E ≃L[ℝ] C) (hq : 2 < q)
    (P : Submodule ℝ E) (A : E → E →L[ℝ] E) (R : E ≃L[ℝ] (ι → ℂ))
    (hP : ∀ z ∈ discBoundary, ∀ v, R v ∈ P₀ z ↔ v ∈ P)
    (hA₀ : ∀ v i, R (A 0 v) i = Complex.I * R v i)
    {s : Set E} (hs : IsOpen s) (hA : ContDiffOn ℝ ∞ A s) (h0 : (0 : E) ∈ s)
    {U : Set W(P)} (hU : IsOpen U) (hu : 0 ∈ U) :
    let V := graphConstantDiscValue e P hq
    let f := graphDiscCoefficientResidual (fun _ ↦ P) V A
    let ev := graphConstantDiscMarkedEvaluation e P hq
    let write := graphConstantDiscConstantWrite e hq P (A 0) R hP hA₀
    ∃ (U' : Set W(P)) (k : OpenPartialHomeomorph {x : W(P) // f x = 0} P),
      IsOpen U' ∧ 0 ∈ U' ∧ U' ⊆ U ∧
      k.source = {x | x.val ∈ U'} ∧ 0 ∈ k.target ∧
      ContDiffAt ℝ ∞ (fun c ↦ (k.symm c).val) 0 ∧
      ∀ x ∈ k.source, k x = ev x.val ∧ x.val = write (k x) ∧
        (x.val.val : ℂ → E × E × E) =ᵐ[μ] jet (fun _ ↦ (k x).val) ∧
        ∀ z : K, V x.val z = (k x).val := by
  let : FiniteDimensional ℝ E := e.symm.toLinearEquiv.finiteDimensional
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : CompleteSpace W(P) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let V := graphConstantDiscValue e P hq
  let f := graphDiscCoefficientResidual (fun _ ↦ P) V A
  let ev := graphConstantDiscMarkedEvaluation e P hq
  let write := graphConstantDiscConstantWrite e hq P (A 0) R hP hA₀
  let D := graphDiscConstantDerivative (p := (q : ℝ≥0∞)) (fun _ ↦ P) (A 0)
  have hd := graphDiscCoefficientResidual_hasFDerivAt_zero (fun _ ↦ P) V hs hA h0
  have hf0 : f 0 = 0 := graphDiscCoefficientResidual_zero _ V A
  have hC : ContDiffAt ℝ ∞ f 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs 0 h0
    let O : Set W(P) := V ⁻¹' ball 0 r
    have hO : IsOpen O := isOpen_ball.preimage V.continuous
    have hz : (0 : W(P)) ∈ O := by
      change V 0 ∈ ball 0 r
      rw [V.map_zero]
      exact mem_ball_self hr
    apply (graphDiscCoefficientResidual_contDiffOn (fun _ ↦ P) V hs hA
      (U := O) ?_).contDiffAt (hO.mem_nhds hz)
    intro x hx z
    apply hball
    apply mem_ball_zero_iff.2
    exact (ContinuousMap.norm_coe_le_norm (V x) z).trans_lt (mem_ball_zero_iff.1 hx)
  let F : W(P) → Lp E (q : ℝ≥0∞) μ × P := fun x ↦ (f x, ev x)
  have hB := graphConstantDiscMarkedDerivative_bijective e hq P (A 0) R hP hA₀
  let L : W(P) ≃L[ℝ] (Lp E (q : ℝ≥0∞) μ × P) :=
    ContinuousLinearEquiv.ofBijective (D.prod ev)
      (LinearMap.ker_eq_bot.2 hB.1) (LinearMap.range_eq_top.2 hB.2)
  have hF : HasFDerivAt F L.toContinuousLinearMap 0 := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd.prodMk ev.hasFDerivAt
  obtain ⟨k, hz, hk0, hkz, hkt, hki, hk⟩ :=
    exists_markedPairedZeroChart F L (hC.prodMk ev.contDiff.contDiffAt) hF
      (Prod.ext hf0 ev.map_zero) hU hu
  let Z := {x : W(P) // f x = 0}
  let x0 : Z := ⟨0, hf0⟩
  let constZero : P → Z := fun c ↦ ⟨write c,
    graphConstantDiscConstantWrite_nonlinear_zero e hq P (A 0) R hP hA₀ V A c⟩
  have hconst : Continuous constZero := write.continuous.subtype_mk _
  have hconst0 : constZero 0 = x0 := Subtype.ext write.map_zero
  let S : Set P := constZero ⁻¹' k.source
  have hS : IsOpen S := k.open_source.preimage hconst
  have hS0 : (0 : P) ∈ S := by
    change constZero 0 ∈ k.source
    rw [hconst0]
    exact hk0
  have hInd : Topology.IsInducing (Subtype.val : Z → W(P)) :=
    Topology.IsInducing.subtypeVal (t := {x : W(P) | f x = 0})
  obtain ⟨O, hO, hOpre⟩ := hInd.isOpen_iff.1 k.open_source
  have hO0 : (0 : W(P)) ∈ O := by
    change x0 ∈ Subtype.val ⁻¹' O
    rw [hOpre]
    exact hk0
  let U' : Set W(P) := U ∩ O ∩ ev ⁻¹' S
  have hU' : IsOpen U' := (hU.inter hO).inter (hS.preimage ev.continuous)
  have hu' : (0 : W(P)) ∈ U' := ⟨⟨hu, hO0⟩, by
    change ev 0 ∈ S
    simpa only [ev.map_zero] using hS0⟩
  let Ω : Set Z := Subtype.val ⁻¹' U'
  have hΩ : IsOpen Ω := hU'.preimage continuous_subtype_val
  let k' := k.restr Ω
  have hsrc : k'.source = {x : Z | x.val ∈ U'} := by
    rw [OpenPartialHomeomorph.restr_source' k Ω hΩ]
    apply Set.ext
    intro x
    constructor
    · exact fun h ↦ h.2
    · intro hx
      exact ⟨(Set.ext_iff.1 hOpre x).1 hx.1.2, hx⟩
  have hzero : x0 ∈ k'.source := (Set.ext_iff.1 hsrc x0).2 hu'
  have hread (x : Z) (hx : x ∈ k'.source) : k' x = ev x.val := by
    exact (hk x ((OpenPartialHomeomorph.restr_source' k Ω hΩ).le hx).1).2
  have hk'z : k' x0 = 0 := (hread x0 hzero).trans ev.map_zero
  refine ⟨U', k', hU', hu', fun _ h ↦ h.1.1, hsrc,
    hk'z ▸ k'.map_source hzero, hki, ?_⟩
  intro x hx
  have hxU := (Set.ext_iff.1 hsrc x).1 hx
  have hxk : x ∈ k.source := ((OpenPartialHomeomorph.restr_source' k Ω hΩ).le hx).1
  have hwk : constZero (ev x.val) ∈ k.source := hxU.2
  have he : x = constZero (ev x.val) := by
    apply k.injOn hxk hwk
    rw [(hk x hxk).2, (hk _ hwk).2]
    exact (graphConstantDiscConstantWrite_mark e hq P (A 0) R hP hA₀ (ev x.val)).symm
  have hwrite : x.val = write (k' x) := by
    rw [hread x hx]
    exact congrArg Subtype.val he
  refine ⟨hread x hx, hwrite, ?_, ?_⟩
  · rw [hwrite]
    exact graphConstantDiscConstantWrite_raw e hq P (A 0) R hP hA₀ (k' x)
  · intro z
    rw [hwrite]
    exact graphConstantDiscKernelEquiv_symm_value e hq P (A 0) R hP hA₀ (k' x) z

end JainFirst.NativeInterface.V2

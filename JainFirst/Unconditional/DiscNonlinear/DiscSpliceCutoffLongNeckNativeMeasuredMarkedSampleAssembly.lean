module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeMeasuredMarkedTraceCore
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeMeasuredSharedSampleRecovery

/-! Assemble the marked column lift and a separate boundary-zero correction
on one original measured row. The same sample reads both. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeInterface.V2 TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {N E H M : Type}
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M}
  {centre : C(Sq, M)} {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- The marked lift is constructed from the actual cutoff columns on the
given measured row. Its legal attaching trace is retained. The other lift
is a separate correction, supported in an interior neighborhood of the
same sample, and has two zero boundary traces. -/
theorem exists_nativeMeasuredMarkedSampleAssembly
    (Acol : Point → N →L[ℝ] E) (κ : Point → ℝ)
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hA : ∀ n : N, ContDiffOn ℝ ∞ (fun z : Point ↦ Acol z n) Floer.closedStrip)
    (hAttach : ∀ (t : ℝ) (n : N),
      (t, if side then (1 : ℝ) else 0) ∈ tsupport κ →
      Acol (t, if side then (1 : ℝ) else 0) n ∈ Q.native.chart.planes side t)
    (hOpp : ∀ t : ℝ, (t, if side then (0 : ℝ) else 1) ∉ tsupport κ)
    (p : Point) (hOne : κ p = 1) (e : (N × N) ≃L[ℝ] E)
    (hCol : ∀ n : N, e (n,0) = Acol p n)
    (U : Set Point) (hU : IsOpen U) (hUI : U ⊆ Floer.openStrip) (hp : p ∈ U) :
    let ξ (n : N) (z : Point) := κ z • Acol z n
    ∃ (L : N →L[ℝ] X) (bK : ContDiffBump p) (K : N →L[ℝ] X) (r : X →L[ℝ] N),
      (∀ n : N,
        (Q.sourceEquiv.symm (L n)).val ∈ stripCore δ Q.native.chart.planes 4 ∧
        (L n).val ∈ conformalEncodedCore (faceSqrtFactor side node ε) δ Q.native.chart.planes ∧
        ((Q.sourceEquiv.symm (L n)).val : Point → E × E × E) =ᵐ[μ] stripJet δ (ξ n) ∧
        (∀ z ∈ Floer.closedStrip, Q.readValue (L n) z = ξ n z) ∧
        (∀ z ∈ Floer.closedStrip,
          (Q.frame (0 : X) z).symm (Q.readValue (L n) z) =
            κ z • (Q.frame (0 : X) z).symm (Acol z n)) ∧
        (∀ t : ℝ, Q.readValue (L n) (t,0) ∈ Q.native.chart.planes false t ∧
          Q.readValue (L n) (t,1) ∈ Q.native.chart.planes true t) ∧
        (∀ t : ℝ, Q.readValue (L n) (t, if side then (0 : ℝ) else 1) = 0) ∧
        (∀ z ∈ Floer.closedStrip, z ∉ tsupport κ → Q.readValue (L n) z = 0) ∧
        ∀ z, z ∉ tsupport κ → stripJet δ (ξ n) z = 0) ∧
      closedBall p bK.rOut ⊆ U ∧
      (∀ u, r u = (e.symm (Q.readValue u p)).1) ∧
      r.comp L = ContinuousLinearMap.id ℝ N ∧
      r.comp K = ContinuousLinearMap.id ℝ N ∧
      (∀ n z, z ∈ Floer.closedStrip → Q.readValue (K n) z = bK z • Acol p n) ∧
      (∀ n t, Q.readValue (K n) (t,0) = 0 ∧ Q.readValue (K n) (t,1) = 0) ∧
      (∀ n, ((Q.sourceEquiv.symm (K n)).val : Point → E × E × E) =ᵐ[μ]
        stripJet δ (fun z : Point ↦ bK z • Acol p n)) ∧
      ∀ n z, z ∉ U → stripJet δ (fun w : Point ↦ bK w • Acol p n) z = 0 := by
  have hInj : Injective (Acol p) := by
    intro n m h
    have hFrame : e (n,0) = e (m,0) :=
      (hCol n).trans (h.trans (hCol m).symm)
    exact congrArg Prod.fst (e.injective hFrame)
  let : FiniteDimensional ℝ N :=
    FiniteDimensional.of_injective (Acol p).toLinearMap hInj
  obtain ⟨L,hMarked⟩ :=
    exists_nativeMeasuredMarkedColumns_mem_traceCore Q Acol κ hκ hκc hA hAttach hOpp
  have hpClosed : p ∈ Floer.closedStrip := Ioo_subset_Icc_self (hUI hp)
  have hLAt (n : N) : Q.readValue (L n) p = Acol p n := by
    obtain ⟨_,_,_,hRead,_⟩ := hMarked n
    have hAt : Q.readValue (L n) p = κ p • Acol p n := hRead p hpClosed
    rw [hAt,hOne,one_smul]
  obtain ⟨bK,K,r,hKb,hr,hrL,hrK,hKRead,hKTrace,hKJet,hKOut⟩ :=
    exists_nativeMeasuredSharedSampleRecovery_of_frameColumn Q p (Acol p)
      e hCol L hLAt U hU hUI hp
  exact ⟨L,bK,K,r,hMarked,hKb,hr,hrL,hrK,hKRead,hKTrace,hKJet,hKOut⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_nativeMeasuredMarkedSampleAssembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_nativeMeasuredMarkedSampleAssembly

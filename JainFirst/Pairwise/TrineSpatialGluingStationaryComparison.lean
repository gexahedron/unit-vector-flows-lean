module

public import JainFirst.Pairwise.TrineSpatialGluingStationaryCovariance
public import JainFirst.Floer.V4.PairExistence.CompactSpliceUniformModel
public import JainFirst.Native.StripAnalysis.StripSpliceSymbolBounds
import all JainFirst.Floer.V4.PairExistence.CompactSpliceCentreModel
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Uniform stationary comparison in the original weighted frame

The common scalar weight correction cancels in the middle-frame
commutator. Compactness then controls its two genuine defects using
the finite first jets, including the derivative of the moving frame.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "Endo" => (E →L[ℝ] E)
local notation "FeatureJet" => (Z × (Point →L[ℝ] Z))

omit [CompleteSpace E] in
/-- A common scalar correction to the value slot cancels exactly, even
when the physical middle frame has nonzero first derivatives. -/
theorem norm_commonWeight_spliceSymbol_comparison_le
    (B : Point → Endo) (z : Point) (A A₀ : Jet →L[ℝ] E)
    (J J₀ K : Endo) (α : ℝ)
    (hA : ∀ j : Jet, A j = j.2.1 + J j.2.2 + K j.1 - α • j.1)
    (hA₀ : ∀ j : Jet, A₀ j = j.2.1 + J₀ j.2.2 - α • j.1) :
    ‖A.comp (stripFibreJetField B z) - (B z).comp A₀‖ ≤
      ‖fderiv ℝ B z (1,0) + J.comp (fderiv ℝ B z (0,1)) + K.comp (B z)‖ +
      ‖J.comp (B z) - (B z).comp J₀‖ := by
  let IdE : Endo := ContinuousLinearMap.id ℝ E
  have h₀ : ∀ j : Jet, A j = j.2.1 + J j.2.2 + (K - α • IdE) j.1 := by
    intro j
    rw [hA]
    simp only [sub_apply,smul_apply,IdE,ContinuousLinearMap.id_apply]
    abel
  have h₁ : ∀ j : Jet, A₀ j = j.2.1 + J₀ j.2.2 + (-α • IdE) j.1 := by
    intro j
    rw [hA₀]
    simp [IdE,sub_eq_add_neg]
  have hCancel : (K - α • IdE).comp (B z) - (B z).comp (-α • IdE) = K.comp (B z) := by
    simpa only [zero_sub,neg_smul,sub_self,zero_smul,add_zero,
      ContinuousLinearMap.comp_zero,sub_zero,IdE] using
      scalar_corrected_splice_symbol K 0 (B z) α α
  have hDefect : fderiv ℝ B z (1,0) + J.comp (fderiv ℝ B z (0,1)) +
      (K - α • IdE).comp (B z) - (B z).comp (-α • IdE) =
      fderiv ℝ B z (1,0) + J.comp (fderiv ℝ B z (0,1)) + K.comp (B z) := by
    rw [add_sub_assoc,hCancel]
  have h := norm_spliceSymbol_commutator_le B z A A₀ J J₀ (K - α • IdE) (-α • IdE) h₀ h₁
  rw [hDefect] at h
  exact h

/-- The literal finite coefficients and the actual inverse-frame first
jet give the weighted central comparison without any discarded terms. -/
theorem norm_compactSpliceStationary_comparison_le
    (Φ : Z × E → E) (J : E → Endo) (q : Point → Z) (z : Point)
    (hΦ : ContDiffAt ℝ ∞ Φ (q z,0)) (hq : DifferentiableAt ℝ q z)
    (hInv : (fiberDerivative Φ (q z,0)).IsInvertible)
    (A A₀ : Jet →L[ℝ] E) (α : ℝ)
    (hA : ∀ j : Jet, A j = j.2.1 +
      compactSplicePrincipal Φ J ((q z,fderiv ℝ q z),0) j.2.2 +
      fiberDerivative (compactSpliceLowerOrder Φ J) ((q z,fderiv ℝ q z),0) j.1 - α • j.1)
    (hA₀ : ∀ j : Jet, A₀ j = j.2.1 + (J 0) j.2.2 - α • j.1) :
    ‖A.comp (stripFibreJetField (compactSpliceCentreFrame Φ ∘ q) z) -
      (compactSpliceCentreFrame Φ (q z)).comp A₀‖ ≤
      ‖(compactSpliceStationaryDefect Φ J (q z,fderiv ℝ q z)).1‖ +
      ‖(compactSpliceStationaryDefect Φ J (q z,fderiv ℝ q z)).2‖ := by
  have hB := (contDiffAt_compactSpliceCentreFrame Φ hΦ hInv).differentiableAt (by simp)
  have h := norm_commonWeight_spliceSymbol_comparison_le (compactSpliceCentreFrame Φ ∘ q) z A A₀
    (compactSplicePrincipal Φ J ((q z,fderiv ℝ q z),0)) (J 0)
    (fiberDerivative (compactSpliceLowerOrder Φ J) ((q z,fderiv ℝ q z),0)) α hA hA₀
  rw [fderiv_comp z hB hq] at h
  exact h

/-- A compact family of stationary finite first jets has one open
neighbourhood in which the sum of the actual two comparison defects
is as small as prescribed. -/
theorem exists_uniform_compactSpliceStationaryDefect
    (Φ : Z × E → E) (J : E → Endo)
    {K : Set FeatureJet} {U : Set (Z × E)} {V : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hJ : ContDiffOn ℝ ∞ J V)
    (hReg : ∀ a ∈ K, (a.1,0) ∈ U ∧ Φ (a.1,0) ∈ V ∧
      (fiberDerivative Φ (a.1,0)).IsInvertible)
    (hZero : ∀ a ∈ K, compactSpliceStationaryDefect Φ J a = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ a ∈ K, ∀ b : FeatureJet, dist b a < η →
      (b.1,0) ∈ U ∧ Φ (b.1,0) ∈ V ∧ (fiberDerivative Φ (b.1,0)).IsInvertible ∧
      ‖(compactSpliceStationaryDefect Φ J b).1‖ +
        ‖(compactSpliceStationaryDefect Φ J b).2‖ < ε := by
  let p (b : FeatureJet) : Z × E := (b.1,0)
  have hp : Continuous p := continuous_fst.prodMk continuous_const
  let U' := p ⁻¹' U
  have hOp : IsOpen U' := hU.preimage hp
  let d := fiberDerivative Φ ∘ p
  have hCd : ContinuousOn d U' := by
    have h := (hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inr ℝ Z E))
    exact h.comp hp.continuousOn (fun _ hb ↦ hb)
  have hCΦ : ContinuousOn (Φ ∘ p) U' :=
    hΦ.continuousOn.comp hp.continuousOn (fun _ hb ↦ hb)
  let W := {b : FeatureJet | p b ∈ U ∧ Φ (p b) ∈ V ∧ (d b).IsInvertible}
  have hW : IsOpen W := by
    have hEq : W = U' ∩ (fun b : FeatureJet ↦ (Φ (p b),d b)) ⁻¹'
        (V ×ˢ {T : Endo | T.IsInvertible}) := by
      ext b
      rfl
    rw [hEq]
    exact (hCΦ.prodMk hCd).isOpen_inter_preimage hOp
      (hV.prod ContinuousLinearMap.isOpen_setOfPred_isInvertible)
  have hKW : K ⊆ W := hReg
  have hC : ContinuousOn (compactSpliceStationaryDefect Φ J) W := by
    intro b hb
    exact (contDiffAt_compactSpliceStationaryDefect Φ J
      ((hΦ _ hb.1).contDiffAt (hU.mem_nhds hb.1))
      ((hJ _ hb.2.1).contDiffAt (hV.mem_nhds hb.2.1)) hb.2.2).continuousAt.continuousWithinAt
  obtain ⟨η,hη,hNear⟩ := exists_uniform_near_compact_spliceModel
    (compactSpliceStationaryDefect Φ J) hK hW hKW hC (half_pos hε)
  refine ⟨η,hη,fun a ha b hb ↦ ?_⟩
  obtain ⟨hMem,hSmall⟩ := hNear a ha b hb
  rw [hZero a ha,dist_zero_right] at hSmall
  have h₀ := (norm_fst_le (compactSpliceStationaryDefect Φ J b)).trans_lt hSmall
  have h₁ := (norm_snd_le (compactSpliceStationaryDefect Φ J b)).trans_lt hSmall
  exact ⟨hMem.1,hMem.2.1,hMem.2.2,by linarith⟩

end JainFirst.Floer.V4

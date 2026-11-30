module

public import JainFirst.Floer.V4.PairExistence.CompactSpliceUniformModel
public import JainFirst.Floer.V4.PairExistence.CompactSpliceCentreModel
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Compact uniformity for the full longitudinal comparison model. -/

public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (E →L[ℝ] E)
local notation "FeatureJet" => (Z × (Point →L[ℝ] Z))

/-- One open feature neighbourhood controls the actual symbol and
inverse frame and their required derivatives near a compact stationary set. -/
theorem exists_uniform_compactSpliceCentreModel (Φ : Z × E → E) (J : E → Endo)
    {K : Set FeatureJet} {U : Set (Z × E)} {V : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hJ : ContDiffOn ℝ ∞ J V)
    (hK₀ : ∀ q ∈ K, (q.1,0) ∈ U ∧ Φ (q.1,0) ∈ V ∧ (fiberDerivative Φ (q.1,0)).IsInvertible)
    {ε : ℝ} (hε : 0 < ε) : ∃ η > (0 : ℝ), ∀ a ∈ K, ∀ b : FeatureJet,
      dist b a < η → (b.1,0) ∈ U ∧ Φ (b.1,0) ∈ V ∧ (fiberDerivative Φ (b.1,0)).IsInvertible ∧
      dist (compactSpliceCentreModel Φ J b) (compactSpliceCentreModel Φ J a) < ε := by
  let p (q : FeatureJet) : Z × E := (q.1,0)
  have hp : Continuous p := continuous_fst.prodMk continuous_const
  let U' := p ⁻¹' U
  have hOp : IsOpen U' := hU.preimage hp
  let d := fiberDerivative Φ ∘ p
  have hCd : ContinuousOn d U' := by
    have h := (hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inr ℝ Z E))
    exact h.comp hp.continuousOn (fun _ hq ↦ hq)
  have hCΦ : ContinuousOn (Φ ∘ p) U' := hΦ.continuousOn.comp hp.continuousOn (fun _ hq ↦ hq)
  let W := {q : FeatureJet | p q ∈ U ∧ Φ (p q) ∈ V ∧ (d q).IsInvertible}
  have hW : IsOpen W := by
    have hEq : W = U' ∩ (fun q : FeatureJet ↦ (Φ (p q), d q)) ⁻¹'
        (V ×ˢ {T : Endo | T.IsInvertible}) := by
      ext q
      rfl
    rw [hEq]
    exact (hCΦ.prodMk hCd).isOpen_inter_preimage hOp
      (hV.prod ContinuousLinearMap.isOpen_setOfPred_isInvertible)
  have hKW : K ⊆ W := hK₀
  have hF : ContinuousOn (compactSpliceCentreModel Φ J) W := by
    intro q hq
    exact (contDiffAt_compactSpliceCentreModel Φ J
      ((hΦ _ hq.1).contDiffAt (hU.mem_nhds hq.1))
      ((hJ _ hq.2.1).contDiffAt (hV.mem_nhds hq.2.1)) hq.2.2).continuousAt.continuousWithinAt
  obtain ⟨η,hη,hB⟩ := exists_uniform_near_compact_spliceModel (compactSpliceCentreModel Φ J) hK hW hKW hF hε
  exact ⟨η,hη,fun a ha b hb ↦ ⟨(hB a ha b hb).1.1,(hB a ha b hb).1.2.1,
    (hB a ha b hb).1.2.2,(hB a ha b hb).2⟩⟩

end JainFirst.Floer.V4

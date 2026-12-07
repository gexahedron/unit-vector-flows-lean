module

public import JainFirst.Unconditional.ContinuationEndJets.Interfaces
import all JainFirst.Unconditional.ContinuationEndJets.Interfaces

/-! Synchronize the two genuine decay rates by their minimum. This does
not change the retained Sobolev weight, end data, or end chord. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Unconditional.ContinuationData Unconditional.ContinuationEndJets
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

theorem continuationEndJetsAt_mono_rate
    {u : ContinuationStrip D lower upper input output}
    {out : Bool} {g : C(ChordInterval, M)} {r r' : ℝ} (h : ContinuationEndJetsAt u out g r)
    (hr : r' ≤ r) : ContinuationEndJetsAt u out g r' := by
  have he (s : ℝ) : Real.exp (-r * |s|) ≤ Real.exp (-r' * |s|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (abs_nonneg s))
  constructor
  · intro V _ _ _ i hi k
    obtain ⟨C,R,hC,hR,hRate⟩ := h.1 i hi k
    exact ⟨C,R,hC,hR,fun s t ht hs ↦
      (hRate s t ht hs).trans (mul_le_mul_of_nonneg_left (he s) hC)⟩
  · intro x K hK hWidth hg k
    obtain ⟨C,R,hC,hR,hRate⟩ := h.2 x K hK hWidth hg k
    refine ⟨C,R,hC,hR,fun s t ht hs ↦ ?_⟩
    exact ⟨(hRate s t ht hs).1,
      (hRate s t ht hs).2.trans (mul_le_mul_of_nonneg_left (he s) hC)⟩

theorem continuationCommonDecayRate_of_fullEndJets
    {u : ContinuationStrip D lower upper input output} {δ : ℝ}
    (h : ContinuationStripFullEndJets u δ) :
    ∃ r > (0 : ℝ), δ < r ∧ ContinuationEndJetsAt u false input r ∧
      ContinuationEndJetsAt u true output r := by
  obtain ⟨rp,rn,hp,hn,hpδ,hnδ,hInput,hOutput,_⟩ := h
  exact ⟨min rp rn,lt_min hp hn,lt_min hpδ hnδ,
    continuationEndJetsAt_mono_rate hInput (min_le_left _ _),
    continuationEndJetsAt_mono_rate hOutput (min_le_right _ _)⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm

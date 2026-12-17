module

public import JainFirst.NativeInterface.V2.Sobolev
import all JainFirst.NativeInterface.Ends
import all JainFirst.NativeInterface.Sobolev
import all JainFirst.NativeInterface.V2.Sobolev

/-!
# Smaller common weights retain actual chord decay

The same geometric exponential estimate applies at any smaller rate.
This lets the stationary principal inverse and the asymptotic realization
use one positive weight.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord P L₀ L₁}

/-- Each actual all-orders asymptotic estimate also holds at a smaller rate. -/
theorem ExponentialChordAsymptotics.of_rate_le {u : Strip input output} {r r' : ℝ}
    (h : ExponentialChordAsymptotics P u r') (hle : r ≤ r') :
    ExponentialChordAsymptotics P u r := by
  intro out x K hK hI hchart n
  obtain ⟨C, R, hC, hR, hbound⟩ := h out x K hK hI hchart n
  refine ⟨C, R, hC, hR, fun s t ht hs ↦ ?_⟩
  obtain ⟨hx, hb⟩ := hbound s t ht hs
  exact ⟨hx, hb.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) (abs_nonneg s))) hC)⟩

namespace V2

/-- The verified real end gap and every required decay estimate survive
a decrease to another positive admissible weight. -/
theorem ChordDecayAcceptance.of_weight_le {δ δ' gap : ℝ}
    (h : ChordDecayAcceptance P input output δ' gap) (hpos : 0 < δ) (hle : δ ≤ δ') :
    ChordDecayAcceptance P input output δ gap := by
  refine ⟨⟨hpos, hle.trans_lt h.1.2⟩, fun r _ hrg u ↦ ?_⟩
  obtain ⟨a, ha, hag⟩ := exists_between h.1.2
  have hx := h.2 (max r a) (ha.trans_le (le_max_right _ _)) (max_lt hrg hag) u
  exact hx.of_rate_le (le_max_left _ _)

end V2

end JainFirst.NativeInterface

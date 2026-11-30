module

public import JainFirst.Floer.AffineBodyCompressionWithRadii
public import JainFirst.NativeInterface.V2.AffineRecoveryRealization
import all JainFirst.Floer.AffineBodyCompressionWithRadii
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.NativeInterface.V2.AffineRecoveryRealization

/-! The actual measured physical coordinates lift to the signed compressed
chart precisely in the range relevant for small relative recovered scales. -/

open Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)
  (R : T.AffineBodyRadii hT)

/-- A measured relative scale below one quarter lies in the target of the
actual moving compression, with all physical scales also below one quarter. -/
theorem recoveryParameters_mem_compressionTarget
    (hInput : ∀ (v : Fin (T.edges+1)) (i : Fin (T.arity v)), ContDiff ℝ ∞ (fun u ↦ (R u v).input i))
    (hOutput : ∀ (v : Fin (T.edges+1)), ContDiff ℝ ∞ (fun u ↦ (R u v).output))
    (d : Domain T.sewnArity)
    (h : ∀ e, T.recoverySewingScale hT d e /
      T.affineBodyCompressionWith hT R (T.recoveryBodyCoordinates hT d) e < 1/4) :
    (∀ e, T.recoverySewingScale hT d e < 1/4) ∧
      T.recoveryParameters hT d ∈ (T.affineBodyCompressionChartWith hT R hInput hOutput).target := by
  let a (e : Fin T.edges) := T.affineBodyCompressionWith hT R (T.recoveryBodyCoordinates hT d) e
  let s (e : Fin T.edges) := T.recoverySewingScale hT d e
  have ha (e : Fin T.edges) : a e ∈ Ioo 0 1 := T.affineBodyCompressionWith_mem_Ioo hT R _ e
  have hAs (e : Fin T.edges) : s e < (1/4) * a e := (div_lt_iff₀ (ha e).1).mp (h e)
  have hs (e : Fin T.edges) : s e < 1/4 :=
    (hAs e).trans (by nlinarith only [(ha e).2])
  refine ⟨hs,?_⟩
  unfold affineBodyCompressionChartWith movingAffineCompressionPartialHomeomorph
  change ∀ e, 1 - a e < Real.exp (-(-Real.log (1 - 4 * s e)))
  intro e
  rw [neg_neg,Real.exp_log (by linarith only [hs e])]
  linarith only [hAs e]

end JainFirst.NativeInterface.V2.DomainTree

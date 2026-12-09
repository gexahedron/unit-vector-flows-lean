module

public import JainFirst.Unconditional.PSS.TrineStripClass
public import JainFirst.CyclicDeformation
public import JainFirst.SmallHamiltonianSupport
public import Mathlib.Algebra.CharP.Algebra
import all JainFirst.Unconditional.PSS.TrineStripClass

/-! # The double cover of the trine strip complex, §4.2 -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.PSS

variable {k : Type} [Field k] [CharP k 2]

/-- The height model fixes the leading counts. The energy and index bounds
put the remaining terms of the labelled operator in lower degrees.
The deck generator acts as 1 + ε, so the two boundary bubbles sum to εw. -/
def CyclicTrineStrips (w : k) (outgoing incoming : Fin 4 → k) : Prop :=
  ∃ (a : Fin 3 → DualNumber (ZMod 2)) (b : Module.Basis (Fin 4) k (Fin 4 → k))
      (L : DualNumber (Module.End k (Fin 4 → k))),
    UpstairsHeightComparison a ∧
    L * L = (0, w • (1 : Module.End k (Fin 4 → k))) ∧
    L.fst (b 0) = (extendDeck (k := k) (a 0)).fst • b 1 ∧
    (∀ j : Fin 3, L.snd (b j.castSucc) - (extendDeck (k := k) (a j)).snd • b j.succ ∈
      Submodule.span k (b '' {i : Fin 4 | i.val ≤ j.val})) ∧
    (∀ j, outgoing j = b.repr (L.fst (b 2)) j) ∧
    (∀ j, incoming j = b.repr (L.fst (b j)) 2)

/-- At zero curvature the ordinary differential kills a cyclic vector and
commutes with its raising operator. Its row and column at chord 2 vanish. -/
theorem CyclicTrineStrips.vanish {w : k} {outgoing incoming : Fin 4 → k}
    (h : CyclicTrineStrips w outgoing incoming) (hw : w = 0) :
    (∀ j, outgoing j = 0) ∧ (∀ j, incoming j = 0) := by
  obtain ⟨a, b, L, height, square, first, leading, hout, hin⟩ := h
  let : CharP (Module.End k (Fin 4 → k)) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k (Fin 4 → k))).injective 2
  have hs : L * L = 0 := square.trans (by apply TrivSqZeroExt.ext <;> simp [hw])
  have comm := CyclicDeformation.commute_of_dual_square_zero L hs
  have hz := CyclicDeformation.eq_zero_of_raising_basis b L.fst L.snd
    (fun v => DFunLike.congr_fun comm v)
    (by simpa [height.blocks] using first)
    (fun j => by simpa [height.blocks] using leading j)
  constructor <;> intro j
  · simp [hout, hz]
  · simp [hin, hz]

end JainFirst.Unconditional.PSS

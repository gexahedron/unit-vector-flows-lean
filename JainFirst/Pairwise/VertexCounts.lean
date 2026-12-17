module

public import Mathlib.LinearAlgebra.Matrix.CharP
public import JainFirst.Pairwise.ReversalCancellation
public import JainFirst.Pairwise.ParityMarkedCounts

/-! # The four-generator weighted count -/

@[expose] public noncomputable section

namespace JainFirst.Pairwise

open scoped BigOperators
open ReversalCancellation

variable {K : Type} [Field K] [CharP K 2]

/-- Every sphere and disc weight in the manuscript is a Laurent monomial in
the edge circulation. A capped rigid strip records the exponents and its torus mark. -/
def stripWeight {ι : Type} [Fintype ι] (f : ι → Kˣ) (exponent : ι → ℤ) : Kˣ :=
  ∏ i, f i ^ exponent i

/-- Finite ordinary counts, indexed by input first and output second. -/
structure VertexStrips (f : Fin 3 → Kˣ) where
  Strip : Fin 4 → Fin 4 → Type
  finite : ∀ x y, Fintype (Strip x y)
  exponent : ∀ {x y}, Strip x y → Fin 3 → ℤ
  mark : ∀ {x y}, Strip x y → Bool

attribute [instance] VertexStrips.finite

namespace VertexStrips

variable {f : Fin 3 → Kˣ} (S : VertexStrips f)

/-- Count matrices use output rows and input columns. -/
def count : Matrix (Fin 4) (Fin 4) K := fun y x ↦
  ∑ u : S.Strip x y, (stripWeight f (S.exponent u) : K)

def odd : Matrix (Fin 4) (Fin 4) K := fun y x ↦
  ParityMarkedCounts.oddPart (fun u : S.Strip x y ↦ (stripWeight f (S.exponent u) : K)) S.mark

def even : Matrix (Fin 4) (Fin 4) K := fun y x ↦
  ParityMarkedCounts.evenPart (fun u : S.Strip x y ↦ (stripWeight f (S.exponent u) : K)) S.mark

/-- Read the same weighted strips from the negative end to the positive end
when the underlying native cochain uses the positive end as input. -/
def reverseEnds : VertexStrips f where
  Strip x y := S.Strip y x
  finite x y := S.finite y x
  exponent := S.exponent
  mark := S.mark

omit [CharP K 2] in
theorem count_reverseEnds : S.reverseEnds.count = S.count.transpose := rfl

omit [CharP K 2] in
theorem count_eq : S.count = S.even + S.odd := by
  ext i j
  exact ParityMarkedCounts.total_eq_even_add_odd _ _

/-- Identities from the local two arcs, parity, compactification and the two
maximum columns of reversal continuation. The other entries are unrestricted. -/
structure Identities : Prop where
  shape : ∃ a b c d e g, S.count = differential a b c d e g
  square : S.count * S.count = 0
  oddBoundary : S.even * S.odd + S.odd * S.even = 0
  markedPos : S.odd 1 0 ≠ 0
  markedNeg : S.odd 3 2 ≠ 0
  continuation : ∃ (F : Matrix (Fin 4) (Fin 4) K) (cPos cNeg : Kˣ),
    (∀ i, F i 0 = if i = 0 then (cPos : K) else 0) ∧
    (∀ i, F i 2 = if i = 2 then (cNeg : K) else 0) ∧
    S.count * F = F * reversal S.count

theorem count_zero (h : S.Identities) : S.count = 0 := by
  obtain ⟨a, b, c, d, e, g, hs⟩ := h.shape
  obtain ⟨F, cp, cn, hp, hn, hF⟩ := h.continuation
  have hc : S.count * S.odd = S.odd * S.count := by
    rw [S.count_eq]
    exact ParityMarkedCounts.commute_of_odd_boundary _ _ h.oddBoundary
  rw [hs]
  exact zero_of_square_reversal_and_parity a b c d e g cp cn F S.odd hp hn
    (hs ▸ h.square) (hs ▸ hF) (hs ▸ hc) cp.ne_zero cn.ne_zero h.markedPos h.markedNeg

end VertexStrips

/-- The native cochain reads the positive end first. The vertex calculation in
the paper follows increasing strip time. Either presentation detects vanishing. -/
inductive VertexEndOrder | native | increasing

def VertexEndOrder.strips {f : Fin 3 → Kˣ} (o : VertexEndOrder) (S : VertexStrips f) :
    VertexStrips f :=
  match o with
  | .native => S
  | .increasing => S.reverseEnds

theorem VertexEndOrder.count_zero {f : Fin 3 → Kˣ} (o : VertexEndOrder) (S : VertexStrips f)
    (h : (o.strips S).Identities) : S.count = 0 := by
  cases o with
  | native => exact S.count_zero h
  | increasing =>
    have ht := S.reverseEnds.count_zero h
    rw [S.count_reverseEnds] at ht
    simpa using congrArg Matrix.transpose ht

end JainFirst.Pairwise

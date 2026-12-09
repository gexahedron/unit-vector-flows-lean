module

public import JainFirst.PaperFaithful.CO2.CyclicEmbedding
public import JainFirst.PaperFaithful.CO2.CyclicCollapse
public import JainFirst.HochschildBarStasheff
import all JainFirst.PaperFaithful.CO2.CyclicEmbedding
import all JainFirst.PaperFaithful.CO2.CyclicCollapse
import all JainFirst.HochschildBarStasheff

/-!
# The cyclic boundary in an arbitrary finite endomorphism basis

The distinguished position survives a contraction outside its block and becomes
the new output when it lies inside. These are exactly the coordinates in the
native counted OC source. They retain all rotations as separate based words.
-/

public noncomputable section

open scoped BigOperators
open TauCeti

namespace JainFirst.PaperFaithful.CO2.CyclicEmbedding

set_option backward.isDefEq.respectTransparency false

variable {k Γ O : Type*} [CommRing k] [CharP k 2]
  {Q : ParityLinearQuiver k O} (C : AInfinityCategory Q)
  (T : O) (b : Module.Basis Γ k (Q.hom T T))

/-- The consecutive cyclic inputs of one operation. -/
@[expose] def block (v : BasedWord Γ) (r a : Fin (v.1 + 1)) : Fin (r.val + 1) → Γ :=
  fun i ↦ v.2 ⟨(a.val + i.val) % (v.1 + 1), Nat.mod_lt _ (by omega)⟩

/-- Collapse a cyclic block with the original distinguished-position convention. -/
@[expose] def collapse (v : BasedWord Γ) (r a : Fin (v.1 + 1)) (y : Γ) : BasedWord Γ :=
  ⟨v.1 - r.val, fun i ↦
    let δ := if a.val = 0 ∨ v.1 + 1 < a.val + r.val + 1 then 0
      else v.1 + 1 - a.val - r.val
    let s := (i.val + δ) % (v.1 - r.val + 1)
    if s = 0 then y else
      v.2 ⟨(a.val + r.val + 1 + (s - 1)) % (v.1 + 1), Nat.mod_lt _ (by omega)⟩⟩

section Boundary

variable [Fintype Γ]

/-- The unsigned cyclic boundary, expressed in a fixed finite endomorphism basis. -/
def boundary : Module.End k (BasedWord Γ →₀ k) :=
  Finsupp.linearCombination k fun v ↦
    ∑ r : Fin (v.1 + 1), ∑ a : Fin (v.1 + 1), ∑ y : Γ,
      (b.repr (HochschildBar.endOperations C.m T (r.val + 1)
        (fun i ↦ b (block v r a i)))) y • Finsupp.single (collapse v r a y) 1

end Boundary

/-- The surviving length in the two equivalent natural-number conventions. -/
theorem size_eq (v : BasedWord Γ) (r : Fin (v.1 + 1)) :
    (v.1 + 1) - r.val = v.1 - r.val + 1 := by have := r.isLt; omega

/-- Cutting the collapsed based word produces exactly the linear replacement word. -/
theorem rotate_collapse (v : BasedWord Γ) (r : Fin (v.1 + 1))
    (j : Fin (v.1 + 1)) (p : Fin (v.1 - r.val + 1)) (y : Γ) :
    let cut := CyclicCuts.forward (v.1 + 1) r.val r.isLt
      (j, Fin.cast (size_eq v r).symm p)
    rotate (collapse v r cut.1 y) (Fin.cast (size_eq v r) cut.2) =
      fun i ↦ if i.val < p.val then
        rotate v j ⟨i.val, by have := i.isLt; have := r.isLt; omega⟩
      else if i = p then y else
        rotate v j ⟨i.val + r.val, by have := i.isLt; have := r.isLt; omega⟩ := by
  funext i
  have h := CyclicCuts.collapse_value r.isLt v.2 y j
    (Fin.cast (size_eq v r).symm p) (Fin.cast (size_eq v r).symm i)
  simpa only [rotate, collapse, size_eq v r, Fin.val_cast, Fin.cast_inj] using h

/-- Moving the cut keeps every input of the inner operation in the same order. -/
theorem block_rotate (v : BasedWord Γ) (r : Fin (v.1 + 1))
    (j : Fin (v.1 + 1)) (p : Fin (v.1 - r.val + 1)) :
    let cut := CyclicCuts.forward (v.1 + 1) r.val r.isLt
      (j, Fin.cast (size_eq v r).symm p)
    block v r cut.1 = fun i : Fin (r.val + 1) ↦
      rotate v j ⟨p.val + i.val, by have := p.isLt; have := i.isLt; omega⟩ := by
  funext i
  unfold block rotate
  apply congrArg v.2
  apply Fin.ext
  exact CyclicCuts.block_coordinate r.isLt j (Fin.cast (size_eq v r).symm p) i

end JainFirst.PaperFaithful.CO2.CyclicEmbedding

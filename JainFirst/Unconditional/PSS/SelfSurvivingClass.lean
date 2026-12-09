module

public import JainFirst.Unconditional.PSS.VertexProductClass

/-!
# One surviving even class of a literal self complex (terminal algebra)

The cycle-versus-boundary argument of `homComplex_homology_zero_nontrivial_of_split`, without
the split-matrix hypotheses: an even cochain `c` of the literal self complex of a count
category with `d c = 0`, and a functional `ℓ` on the generators with `ℓ ∘ d = 0` and
`ℓ c = 1`, give nontrivial even homology. `SelfSurvivingClass` packages the hypothesis; it is
the single vertex hypothesis of the M5 assembly (`SelectedDirectSelfNonzero.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open scoped BigOperators

namespace JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] [CharP k 2] {O : Type} {G : O → O → Type}
  [∀ X Y, Fintype (G X Y)] (deg : ∀ X Y, G X Y → ZMod 2)
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) deg)) (a : O)

/-- **One surviving even class** of the literal self complex at `a`: an even cochain `c`
(supported on generators of degree `0`) with `d c = 0`, and a functional `ℓ` on the
generators that vanishes on every boundary, with `ℓ c = 1`. -/
def SelfSurvivingClass : Prop :=
  ∃ (c : G a a →₀ k) (ℓ : G a a → k),
    selfDifferential deg C a c = 0 ∧
    (∀ b : G a a →₀ k, ∑ y, selfDifferential deg C a b y * ℓ y = 0) ∧
    ∑ x, c x * ℓ x = 1 ∧
    ∀ x, c x ≠ 0 → deg a a x = 0

/-- **Terminal algebra.** A surviving even class gives nontrivial even homology of the
literal Hom complex. -/
theorem homComplex_homology_zero_nontrivial_of_survivingClass
    (h : SelfSurvivingClass deg C a) : Nontrivial ((C.homComplex a a).homology 0) := by
  classical
  obtain ⟨ch, lam, hcyc, hbdry, hpair, hdeg⟩ := h
  let D := selfDifferential deg C a
  have hmem : ch ∈ Finsupp.supported k k {x | deg a a x = 0} := by
    rw [Finsupp.mem_supported]
    intro x hx
    exact hdeg x (Finsupp.mem_support_iff.mp hx)
  let y0 : (C.homComplex a a).X 0 := ⟨ch, hmem⟩
  have hy0 : (C.homComplex a a).d 0 (0 + 1) y0 = 0 := by
    apply Subtype.ext
    exact (C.homComplex_d_apply a a 0 y0).trans hcyc
  have hn : (ComplexShape.up (ZMod 2)).next 0 = 0 + 1 :=
    (ComplexShape.up _).next_eq' (ComplexShape.up_mk 0 (0 + 1) rfl)
  have hp : (ComplexShape.up (ZMod 2)).prev 0 = 1 :=
    (ComplexShape.up _).prev_eq' (ComplexShape.up_mk 1 0 (by decide))
  let z0 : LinearMap.ker ((C.homComplex a a).d 0 (0 + 1)).hom := ⟨y0, hy0⟩
  refine nontrivial_of_ne ((C.homComplex a a).moduleCatKerHomologyClass hn z0) 0 ?_
  intro h0
  rw [(C.homComplex a a).moduleCatKerHomologyClass_eq_moduleCatHomologyClass hn,
    (C.homComplex a a).moduleCatHomologyClass_eq_zero_iff hn _ _ hp] at h0
  obtain ⟨b, hb⟩ := h0
  have h2 : ((C.homComplex a a).d 1 0 b).val = D b.val := C.homComplex_d_apply a a 1 b
  have hbval : D b.val = ch := h2.symm.trans (congrArg Subtype.val hb)
  have := hbdry b.val
  rw [hbval, hpair] at this
  exact one_ne_zero this

end JainFirst.Unconditional.PSS

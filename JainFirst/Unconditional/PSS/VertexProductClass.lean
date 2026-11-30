module

public import JainFirst.Unconditional.PSS.ProductClass
public import JainFirst.FloerTensor
public import JainFirst.FloerCountData
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# A surviving even class of the literal split self complex

If the literal self differential of a count category has, in an identification of its
generators with tuples of factor generators and up to a diagonal unit gauge `u`, the split
coefficient table `splitCoeff d` of factor count matrices `d v`, and each factor has a vector
`c v` with `c v ⬝ d v = 0`, a vector `l v` with `d v ⬝ l v = 0` and `c v ⬝ l v = 1` (one surviving
class with its functional), then the even homology of the literal Hom complex is nontrivial,
provided the product class lies in degree `0`. Factor complexes, factor `d² = 0` and Künneth
are not used.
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
  {ι : Type} [Fintype ι] [DecidableEq ι] {Cf : ι → Type} [∀ v, Fintype (Cf v)]
  [∀ v, DecidableEq (Cf v)]

/-- The literal differential as a linear map of free modules on the self generators. -/
abbrev selfDifferential : (G a a →₀ k) →ₗ[k] (G a a →₀ k) := C.m.differential a a

omit [∀ X Y, Fintype (G X Y)] in
theorem selfDifferential_apply (b : G a a →₀ k) (z : G a a) [Fintype (G a a)] :
    selfDifferential deg C a b z =
      ∑ x, b x * selfDifferential deg C a (Finsupp.single x 1) z := by
  conv_lhs => rw [← Finsupp.univ_sum_single b]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Only rows meeting the cycle or columns meeting its detector enter the pairing. -/
theorem homComplex_homology_zero_nontrivial_of_split_on_support (e : G a a ≃ ∀ v, Cf v) (u : G a a → kˣ)
    (d : ∀ v, Cf v → Cf v → k)
    (c l : ∀ v, Cf v → k)
    (hd : ∀ x y : G a a, ((∀ v, c v (e x v) ≠ 0) ∨ (∀ v, l v (e y v) ≠ 0)) →
      selfDifferential deg C a (Finsupp.single x 1) y =
      (u x : k) * (u y : k)⁻¹ * splitCoeff d (e x) (e y))
    (hc : ∀ v b, ∑ a', c v a' * d v a' b = 0)
    (hl : ∀ v a', ∑ b, d v a' b * l v b = 0) (hcl : ∀ v, ∑ a', c v a' * l v a' = 1)
    (hdeg : ∀ x, (∀ v, c v (e x v) ≠ 0) → deg a a x = 0) :
    Nontrivial ((C.homComplex a a).homology 0) := by
  classical
  let D := selfDifferential deg C a
  let cc : G a a → k := fun x ↦ (∏ v, c v (e x v)) * (u x : k)⁻¹
  let ch : G a a →₀ k := Finsupp.equivFunOnFinite.symm cc
  let lam : G a a → k := fun y ↦ (∏ v, l v (e y v)) * (u y : k)
  have hcyc : D ch = 0 := by
    ext z
    rw [selfDifferential_apply, Finsupp.coe_zero, Pi.zero_apply]
    have h1 : ∀ x, ch x * D (Finsupp.single x 1) z =
        (u z : k)⁻¹ * ((∏ v, c v (e x v)) * splitCoeff d (e x) (e z)) := by
      intro x
      change cc x * D (Finsupp.single x 1) z = _
      by_cases nz : ∀ v, c v (e x v) ≠ 0
      · rw [hd x z (Or.inl nz)]
        simp only [cc]
        field_simp
      · push Not at nz
        obtain ⟨v,hv⟩ := nz
        have hz : (∏ j, c j (e x j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) hv
        simp [cc, hz]
    rw [Finset.sum_congr rfl fun x _ ↦ h1 x, ← Finset.mul_sum,
      Equiv.sum_comp e (fun x' ↦ (∏ v, c v (x' v)) * splitCoeff d x' (e z)),
      sum_prod_mul_splitCoeff d c hc, mul_zero]
  have hbdry : ∀ b : G a a →₀ k, ∑ y, D b y * lam y = 0 := by
    intro b
    have h1 : ∀ y, D b y * lam y = ∑ x, b x * (u x : k) *
        (splitCoeff d (e x) (e y) * ∏ v, l v (e y v)) := by
      intro y
      rw [selfDifferential_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases nz : ∀ v, l v (e y v) ≠ 0
      · rw [hd x y (Or.inr nz)]
        simp only [lam]
        field_simp
      · push Not at nz
        obtain ⟨v,hv⟩ := nz
        have hz : (∏ j, l j (e y j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) hv
        simp [lam, hz]
    rw [Finset.sum_congr rfl fun y _ ↦ h1 y, Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [← Finset.mul_sum, Equiv.sum_comp e (fun y' ↦ splitCoeff d (e x) y' * ∏ v, l v (y' v)),
      sum_splitCoeff_mul_prod d l hl, mul_zero]
  have hpair : ∑ x, ch x * lam x = 1 := by
    have h1 : ∀ x, ch x * lam x = (∏ v, c v (e x v)) * ∏ v, l v (e x v) := by
      intro x
      change cc x * lam x = _
      simp only [cc, lam]
      field_simp
    rw [Finset.sum_congr rfl fun x _ ↦ h1 x,
      Equiv.sum_comp e (fun x' ↦ (∏ v, c v (x' v)) * ∏ v, l v (x' v)), sum_prod_mul_prod]
    exact Finset.prod_eq_one fun v _ ↦ hcl v
  have hmem : ch ∈ Finsupp.supported k k {x | deg a a x = 0} := by
    rw [Finsupp.mem_supported]
    intro x hx
    have hx' : cc x ≠ 0 := Finsupp.mem_support_iff.mp hx
    apply hdeg x
    intro v hv
    exact hx' (by simp only [cc]; rw [Finset.prod_eq_zero (Finset.mem_univ v) hv, zero_mul])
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

/-- **Surviving product class.** -/
theorem homComplex_homology_zero_nontrivial_of_split (e : G a a ≃ ∀ v, Cf v) (u : G a a → kˣ)
    (d : ∀ v, Cf v → Cf v → k)
    (hd : ∀ x y : G a a, selfDifferential deg C a (Finsupp.single x 1) y =
      (u x : k) * (u y : k)⁻¹ * splitCoeff d (e x) (e y))
    (c l : ∀ v, Cf v → k) (hc : ∀ v b, ∑ a', c v a' * d v a' b = 0)
    (hl : ∀ v a', ∑ b, d v a' b * l v b = 0) (hcl : ∀ v, ∑ a', c v a' * l v a' = 1)
    (hdeg : ∀ x, (∀ v, c v (e x v) ≠ 0) → deg a a x = 0) :
    Nontrivial ((C.homComplex a a).homology 0) :=
  homComplex_homology_zero_nontrivial_of_split_on_support deg C a e u d c l
    (fun x y _ => hd x y) hc hl hcl hdeg

end JainFirst.Unconditional.PSS

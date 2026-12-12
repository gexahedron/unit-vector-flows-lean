module

public import JainFirst.Pairwise.VertexInvariantQuadratic
public import Mathlib.Algebra.DualNumber
public import JainFirst.Pairwise.NativeHeightCompletedSwap
import JainFirst.Pairwise.NativeSelectedStageChainClass
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripQuotientClass
import all JainFirst.Pairwise.NativeVertexSwapDegrees
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The local norm at a cubic vertex

Only fractions with invertible specialized denominators participate.
Evaluate the two independent binary forms by an explicit assignment to
the edge variables. The constant terms of the two normalized counts are
Frobenius conjugate.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical

namespace JainFirst.Pairwise.VertexDualNumbers

open GenericCirculation TrivSqZeroExt

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000

variable {E F : Type} [Field F]

local notation "ι" => algebraMap (Poly E) (Coeff E)

/-- Valid specialization of a fraction. The chosen denominator maps to a unit. -/
private def Specializes (ev : Poly E →+* DualNumber F) (x : Coeff E) (u : DualNumber F) : Prop :=
  ∃ p d, IsUnit (ev d) ∧ x * ι d = ι p ∧ u * ev d = ev p

namespace Specializes

variable {ev : Poly E →+* DualNumber F} {x y : Coeff E} {u v : DualNumber F}

private theorem unique (h : Specializes ev x u) (h' : Specializes ev x v) : u = v := by
  obtain ⟨p, d, hd, hx, hu⟩ := h
  obtain ⟨q, e, he, hy, hv⟩ := h'
  have eq : p * e = q * d := by
    apply IsFractionRing.injective (Poly E) (Coeff E)
    rw [map_mul, map_mul, ← hx, ← hy, mul_right_comm]
  apply (hd.mul he).mul_right_cancel
  rw [← mul_assoc, hu, mul_comm (ev d), ← mul_assoc, hv, ← map_mul, ← map_mul, eq]

private theorem poly (ev : Poly E →+* DualNumber F) (p : Poly E) :
    Specializes ev (ι p) (ev p) := ⟨p, 1, by simp, by simp, by simp⟩

private theorem zero (ev : Poly E →+* DualNumber F) :
    Specializes ev 0 0 := by simpa using poly ev 0

private theorem one (ev : Poly E →+* DualNumber F) :
    Specializes ev 1 1 := by simpa using poly ev 1

private theorem add (h : Specializes ev x u) (h' : Specializes ev y v) :
    Specializes ev (x+y) (u+v) := by
  obtain ⟨p, d, hd, hx, hu⟩ := h
  obtain ⟨q, e, he, hy, hv⟩ := h'
  refine ⟨p * e + q * d, d * e, by rw [map_mul]; exact hd.mul he, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]
    ring
  · rw [map_add, map_mul, map_mul, map_mul, ← hu, ← hv]
    ring

private theorem mul (h : Specializes ev x u) (h' : Specializes ev y v) :
    Specializes ev (x*y) (u*v) := by
  obtain ⟨p, d, hd, hx, hu⟩ := h
  obtain ⟨q, e, he, hy, hv⟩ := h'
  refine ⟨p * q, d * e, by rw [map_mul]; exact hd.mul he, ?_, ?_⟩
  · rw [map_mul, map_mul, mul_mul_mul_comm, hx, hy]
  · rw [map_mul, map_mul, mul_mul_mul_comm, hu, hv]

private theorem inv {a : (Coeff E)ˣ} {b : (DualNumber F)ˣ} (h : Specializes ev a b) :
    Specializes ev (a⁻¹ : (Coeff E)ˣ) (b⁻¹ : (DualNumber F)ˣ) := by
  obtain ⟨p, d, hd, hx, hu⟩ := h
  refine ⟨d, p, hu ▸ b.isUnit.mul hd, ?_, ?_⟩
  · rw [← hx, ← mul_assoc, Units.inv_mul, one_mul]
  · rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]

private theorem pow {a : (Coeff E)ˣ} {b : (DualNumber F)ˣ} (h : Specializes ev a b) (n : ℕ) :
    Specializes ev (a ^ n : (Coeff E)ˣ) (b ^ n : (DualNumber F)ˣ) := by
  induction n with
  | zero => simpa using one ev
  | succ n ih => simpa only [pow_succ, Units.val_mul] using ih.mul h

private theorem zpow {a : (Coeff E)ˣ} {b : (DualNumber F)ˣ} (h : Specializes ev a b) (n : ℤ) :
    Specializes ev (a ^ n : (Coeff E)ˣ) (b ^ n : (DualNumber F)ˣ) := by
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n => simpa only [zpow_negSucc] using (h.pow (n+1)).inv

private theorem sum {I : Type} [Fintype I] (x : I → Coeff E) (u : I → DualNumber F)
    (h : ∀ i, Specializes ev (x i) (u i)) :
    Specializes ev (∑ i, x i) (∑ i, u i) := by
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using zero ev
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

end Specializes

/-- A closed weight from its three signed exponents. -/
def term {R : Type} [CommRing R] (x : Fin 3 → Rˣ) (d : Fin 3 → ℤ) : Rˣ :=
  ∏ i, x i ^ d i

private theorem specializes_term {ev : Poly E →+* DualNumber F}
    {x : Fin 3 → (Coeff E)ˣ} {u : Fin 3 → (DualNumber F)ˣ}
    (h : ∀ i, Specializes ev (x i) (u i)) (d : Fin 3 → ℤ) :
    Specializes ev (term x d) (term u d) := by
  simp only [term, Fin.prod_univ_three, Units.val_mul]
  exact (((h 0).zpow _).mul ((h 1).zpow _)).mul ((h 2).zpow _)

/-- The factor swap fixes the first coordinate throughout. -/
def swap : Equiv.Perm (Fin 3) := Equiv.swap 1 2

def total {I R : Type} [Fintype I] [CommRing R] (x : Fin 3 → Rˣ)
    (d : I → Fin 3 → ℤ) : R := ∑ i, (term x (d i) : R)

variable [CharP F 2]

private theorem conjugate {I : Type} [Fintype I] (u : Fin 3 → (DualNumber F)ˣ)
    (h : ∀ i, (u (swap i)).val.fst = frobenius F 2 (u i).val.fst)
    (d : I → Fin 3 → ℤ) :
    (total (u ∘ swap) d).fst = (total u d).fst ^ 2 := by
  let p := (fstHom F F F).toRingHom
  let g := (frobenius F 2).comp p
  have hc (i : Fin 3) :
      Units.map p.toMonoidHom (u (swap i)) = Units.map g.toMonoidHom (u i) :=
    Units.ext (h i)
  have he (i : I) :
      Units.map p.toMonoidHom (term (u ∘ swap) (d i)) =
      Units.map g.toMonoidHom (term u (d i)) := by
    simp only [term, Function.comp_apply, map_prod, map_zpow, hc]
  change p (total (u ∘ swap) d) = g (total u d)
  simp only [total, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg Units.val (he i)

private theorem norm_ne_eps {I : Type} [Fintype I] (u : Fin 3 → (DualNumber F)ˣ)
    (h : ∀ i, (u (swap i)).val.fst = frobenius F 2 (u i).val.fst)
    (d : I → Fin 3 → ℤ) (c : (DualNumber F)ˣ) :
    c.val * (total u d * total (u ∘ swap) d) ≠ DualNumber.eps := by
  intro he
  have hf := congrArg TrivSqZeroExt.fst he
  have hc : c.val.fst ≠ 0 := (isUnit_iff_isUnit_fst.mp c.isUnit).ne_zero
  have hz : (total u d).fst = 0 := by
    simpa [fst_mul, conjugate u h d, hc, mul_eq_zero] using hf
  have ht : (total (u ∘ swap) d).fst = 0 := by rw [conjugate u h, hz, zero_pow (by decide : 2 ≠ 0)]
  have hs := congrArg TrivSqZeroExt.snd he
  simp only [DualNumber.snd_mul, fst_mul, hz, ht, mul_zero, zero_mul, add_zero,
    DualNumber.snd_eps] at hs
  exact zero_ne_one hs

open Polynomial in
private theorem root : ∃ w : AlgebraicClosure (ZMod 2), w ^ 2 + w + 1 = 0 := by
  let p : Polynomial (AlgebraicClosure (ZMod 2)) := C 1 * X ^ 2 + C 1 * X + C 1
  have hp : p.degree = 2 := degree_quadratic one_ne_zero
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root p (by rw [hp]; norm_num)
  exact ⟨w, by simpa [Polynomial.IsRoot, p] using hw⟩

private theorem test_units {w : F} (hw : w ^ 2 + w + 1 = 0) :
    ∃ u : Fin 3 → (DualNumber F)ˣ,
      (u 0).val = 1 ∧ (u 2).val = (u 0).val + (u 1).val ∧
      (∀ i, (u (swap i)).val.fst = frobenius F 2 (u i).val.fst) ∧
      (u 0).val ^ 2 + (u 0).val * (u 1).val + (u 1).val ^ 2 = DualNumber.eps := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  have h2 : w ^ 2 = 1 + w := by
    rw [add_assoc] at hw
    rw [add_comm 1 w, add_eq_zero_iff_eq_neg.mp hw, CharTwo.neg_eq]
  let a : DualNumber F := ⟨w, 1⟩
  have ha : IsUnit a := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hw0)
  have hb : IsUnit (1+a) := by
    apply isUnit_iff_isUnit_fst.mpr
    change IsUnit (1 + w)
    rw [← h2]
    exact (isUnit_iff_ne_zero.mpr hw0).pow 2
  refine ⟨![1, ha.unit, hb.unit], rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (1 : F) = 1 ^ 2
      simp
    · exact h2.symm
    · change w = (1 + w) ^ 2
      rw [CharTwo.add_sq, one_pow, h2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · change (1 : DualNumber F) ^ 2 + 1 * a + a ^ 2 = DualNumber.eps
    rw [one_pow, one_mul, pow_two]
    apply TrivSqZeroExt.ext
    · change 1 + w + w*w = 0
      rw [← pow_two, h2, CharTwo.add_self_eq_zero]
    · rw [snd_add, DualNumber.snd_mul]
      change 0 + 1 + (w * 1 + 1 * w) = (1 : F)
      rw [mul_one, one_mul, CharTwo.add_self_eq_zero, add_zero, zero_add]

variable [Fintype E]

omit [CharP F 2] in
open MvPolynomial in
private theorem evaluate_form (f : ZMod 2 →+* DualNumber F)
    (a r s : E → ZMod 2) (t : DualNumber F) :
    eval₂Hom f (fun j ↦ f (r j) + f (s j) * t) (linearForm a) =
      f (pairing a r) + f (pairing a s) * t := by
  simp only [linearForm, pairing, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X',
    mul_add, ← mul_assoc, Finset.sum_add_distrib, Finset.sum_mul]

private theorem specialize_triple {a b c : E → ZMod 2}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : a + b = c)
    (u : Fin 3 → (DualNumber F)ˣ) (hu : (u 0).val = 1)
    (hz : (u 2).val = (u 0).val + (u 1).val) :
    ∃ ev : Poly E →+* DualNumber F, ∀ i : Fin 3,
      Specializes ev (ι (linearForm (![a,b,c] i))) (u i).val := by
  have hn : a ≠ b := by
    intro he
    apply hc
    rw [← h, he]
    exact funext fun i ↦ CharTwo.add_self_eq_zero (b i)
  obtain ⟨r, hrb, hra⟩ := exists_pairing_zero_one ha (Ne.symm hn)
  obtain ⟨s, hsa, hsb⟩ := exists_pairing_zero_one hb hn
  let f := (inlHom F F).comp (ZMod.castHom (dvd_refl 2) F)
  let ev := MvPolynomial.eval₂Hom f (fun j ↦ f (r j) + f (s j) * (u 1).val)
  have ex : ev (linearForm a) = (u 0).val := by
    rw [evaluate_form, hra, hsa, map_one, map_zero, zero_mul, add_zero, hu]
  have ey : ev (linearForm b) = (u 1).val := by
    rw [evaluate_form, hrb, hsb, map_zero, map_one, one_mul, zero_add]
  have ez : ev (linearForm c) = (u 2).val := by
    rw [← h, linearForm_add, map_add, ex, ey, hz]
  refine ⟨ev, fun i ↦ ?_⟩
  have eq : ev (linearForm (![a,b,c] i)) = (u i).val := by
    fin_cases i
    · exact ex
    · exact ey
    · exact ez
  exact eq ▸ Specializes.poly ev (linearForm (![a,b,c] i))

omit [Fintype E] in
private theorem exclude {I : Type} [Fintype I] (x : Fin 3 → (Coeff E)ˣ)
    {ev : Poly E →+* DualNumber F} (u : Fin 3 → (DualNumber F)ˣ)
    (hu : ∀ i, Specializes ev (x i) (u i))
    (hf : ∀ i, (u (swap i)).val.fst = frobenius F 2 (u i).val.fst)
    (hq : (u 0).val ^ 2 + (u 0).val * (u 1).val + (u 1).val ^ 2 = DualNumber.eps)
    (c : Fin 3 → ℤ) (d : I → Fin 3 → ℤ) :
    (x 0).val * (x 1).val * (x 2).val *
        ((term x c).val * (total x d * total (x ∘ swap) d)) ≠
      (x 0).val ^ 2 + (x 0).val * (x 1).val + (x 1).val ^ 2 := by
  intro he
  have h1 : Specializes ev (total x d) (total u d) :=
    Specializes.sum _ _ fun i ↦ specializes_term hu (d i)
  have h2 : Specializes ev (total (x ∘ swap) d) (total (u ∘ swap) d) :=
    Specializes.sum _ _ fun i ↦ specializes_term
      (x := x ∘ swap) (u := u ∘ swap) (fun j ↦ hu (swap j)) (d i)
  have hl := (((hu 0).mul (hu 1)).mul (hu 2)).mul ((specializes_term hu c).mul (h1.mul h2))
  have hr := (((hu 0).mul (hu 0)).add ((hu 0).mul (hu 1))).add ((hu 1).mul (hu 1))
  rw [he, pow_two, pow_two] at hl
  have eq := hl.unique hr
  rw [← pow_two, ← pow_two, hq, ← mul_assoc] at eq
  exact norm_ne_eps u hf d (u 0 * u 1 * u 2 * term u c) eq

omit [Fintype E] in
/-- Normalize the complete forward and reindexed return fibres at the
same strip. Only the closed pair and closed differences need exponents. -/
private theorem normalize {I : Type} [Fintype I] [Nonempty I]
    (x : Fin 3 → (Coeff E)ˣ) (w r : I → (Coeff E)ˣ)
    (closed : ∀ i, ∃ c, w i * r i = term x c)
    (differences : ∀ i j, ∃ d, w i / w j = term x d ∧
      r i / r j = term (x ∘ swap) d) :
    ∃ c, ∃ d : I → Fin 3 → ℤ, (∑ i, (w i).val) * (∑ i, (r i).val) =
      (term x c).val * (total x d * total (x ∘ swap) d) := by
  let j : I := Classical.choice ‹Nonempty I›
  obtain ⟨c, hc⟩ := closed j
  choose d hw hr using fun i ↦ differences i j
  have hL : (∑ i, (w i).val) = (w j).val * total x d := by
    rw [total, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← hw i, ← Units.val_mul, mul_div_cancel]
  have hR : (∑ i, (r i).val) = (r j).val * total (x ∘ swap) d := by
    rw [total, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← hr i, ← Units.val_mul, mul_div_cancel]
  refine ⟨c, d, ?_⟩
  rw [hL, hR, ← hc, Units.val_mul, mul_mul_mul_comm]

/-- At the given vertex the complete product of the opposite crossing
entries is zero. `r` lists the opposite fibre in swap order. The numerator
alternative is required only at this single generic circulation. -/
theorem vertex_diagonal_zero {V I : Type} [Fintype I]
    (G : Graph V E) (hb : G.Bridgeless) (v : V) (φ : Fin 3 ≃ G.Incident v)
    (w r : I → (Coeff E)ˣ) :
    let x := fun i ↦ circulation G hb (φ i).val.1
    let q := (∑ i, (w i).val) * (∑ i, (r i).val)
    (∀ i, ∃ c, w i * r i = term x c) →
    (∀ i j, ∃ d, w i / w j = term x d ∧ r i / r j = term (x ∘ swap) d) →
    (x 0).val * (x 1).val * (x 2).val * q ∈
      ({0, (x 0).val ^ 2 + (x 0).val * (x 1).val + (x 1).val ^ 2} : Set (Coeff E)) →
    q = 0 := by
  intro x q closed differences alt
  cases isEmpty_or_nonempty I with
  | inl he => simp [q]
  | inr ne =>
    rcases alt with h | h
    · exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero (mul_ne_zero (x 0).ne_zero (x 1).ne_zero) (x 2).ne_zero)
    change (x 0).val * (x 1).val * (x 2).val * q =
      (x 0).val ^ 2 + (x 0).val * (x 1).val + (x 1).val ^ 2 at h
    obtain ⟨c, d, hn⟩ := normalize x w r closed differences
    obtain ⟨t, ht⟩ := root
    obtain ⟨u, hu, hz, hf, hq⟩ := test_units ht
    obtain ⟨ev, hev⟩ := specialize_triple
      (binaryCoefficient_ne_zero G hb (φ 0).val.1)
      (binaryCoefficient_ne_zero G hb (φ 1).val.1)
      (binaryCoefficient_ne_zero G hb (φ 2).val.1)
      (binaryCoefficient_vertex G hb v φ) u hu hz
    have hu' (i : Fin 3) : Specializes ev (x i) (u i) := by
      fin_cases i
      · exact hev 0
      · exact hev 1
      · exact hev 2
    exact (exclude x u hu' hf hq c d (by rw [← hn]; exact h)).elim

section Native

open CategoryTheory TauCeti Floer Floer.SplitProduct NativeTorusWeights
open scoped Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "P" => PolygonClass (TopCat.of TrineProduct) nativeLabels
local notation "Ch" D:max => HamiltonianChord D (nativeLabels false) (nativeLabels true)

variable {D : StripData trineProductForm} {a b : Ch D}

private theorem moduli_boundary (q : StripModuli a b) :
    PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels q.polygonClass =
      NativeSelectedStageChain.chordEndChain a - NativeSelectedStageChain.chordEndChain b := by
  induction q using Quotient.inductionOn with
  | h u => exact NativeSelectedStageChain.strip_boundary u.val

omit [Fintype E] in
private theorem as_term (x : Fin 3 → (Coeff E)ˣ) (A : P) :
    nativeDegreeWeight (fun i ↦ (x i)⁻¹) A = term x (-nativePolygonDegrees A) := by
  simp only [nativeDegreeWeight_apply, term, Pi.neg_apply, inv_zpow, zpow_neg]

omit [Fintype E] in
private theorem ratio (x : Fin 3 → (Coeff E)ˣ) (i j : IsolatedStrip a b) :
    nativeModuliWeight (fun k ↦ (x k)⁻¹) i.val /
        nativeModuliWeight (fun k ↦ (x k)⁻¹) j.val =
      nativeDegreeWeight (fun k ↦ (x k)⁻¹) (i.val.polygonClass - j.val.polygonClass) := by
  rw [nativeDegreeWeight_eq_closed _ _ (by rw [map_sub, moduli_boundary, moduli_boundary, sub_self])]
  rw [div_eq_iff_eq_mul]
  unfold nativeModuliWeight
  rw [← nativePolygonWeight_add, sub_add_cancel]

/-- The diagonal product of the two opposite native entries at the original
generic character vanishes under the numerator alternative. The actual
geometric swap is used on the complete isolated quotient. -/
theorem native_diagonal_zero {V : Type} (G : Graph V E) (hb : G.Bridgeless)
    (v : V) (φ : Fin 3 ≃ G.Incident v)
    [Fintype (IsolatedStrip a b)] [Fintype (IsolatedStrip b a)]
    (e : IsolatedStrip a b ≃ IsolatedStrip b a)
    (he : ∀ i, (e i).val.polygonClass = nativeSwapLabelledClassMap i.val.polygonClass) :
    let x := fun i ↦ circulation G hb (φ i).val.1
    let lam := fun i ↦ (x i)⁻¹
    let q := (∑ i : IsolatedStrip a b, (nativeModuliWeight lam i.val : Coeff E)) *
      (∑ j : IsolatedStrip b a, (nativeModuliWeight lam j.val : Coeff E))
    (x 0).val * (x 1).val * (x 2).val * q ∈
      ({0, (x 0).val ^ 2 + (x 0).val * (x 1).val + (x 1).val ^ 2} : Set (Coeff E)) →
    q = 0 := by
  intro x lam q
  dsimp only [q]
  rw [← e.sum_comp (fun j ↦ (nativeModuliWeight lam j.val : Coeff E))]
  apply vertex_diagonal_zero G hb v φ (fun i ↦ nativeModuliWeight lam i.val)
    (fun i ↦ nativeModuliWeight lam (e i).val)
  · intro i
    let A : P := i.val.polygonClass + (e i).val.polygonClass
    have hc : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels A = 0 := by
      unfold A
      rw [map_add, moduli_boundary, moduli_boundary,
        sub_add_sub_cancel, sub_self]
    refine ⟨-nativePolygonDegrees A, ?_⟩
    unfold nativeModuliWeight
    rw [← nativePolygonWeight_add]
    exact (nativeDegreeWeight_eq_closed lam A hc).symm.trans (as_term x A)
  · intro i j
    let A : P := i.val.polygonClass - j.val.polygonClass
    have hc : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels A = 0 := by
      unfold A
      rw [map_sub, moduli_boundary, moduli_boundary, sub_self]
    refine ⟨-nativePolygonDegrees A, (ratio x i j).trans (as_term x A), ?_⟩
    change nativeModuliWeight (fun k ↦ (x k)⁻¹) (e i).val /
        nativeModuliWeight (fun k ↦ (x k)⁻¹) (e j).val = _
    have hm : nativeSwapLabelledClassMap A = nativeSwapLabelledClassMap i.val.polygonClass -
        nativeSwapLabelledClassMap j.val.polygonClass :=
      map_sub (ConcreteCategory.hom nativeSwapLabelledClassMap) _ _
    rw [ratio, he, he, ← hm, nativeDegreeWeight_swap_closed _ _ hc]
    exact as_term (x ∘ swap) A

end Native

end JainFirst.Pairwise.VertexDualNumbers

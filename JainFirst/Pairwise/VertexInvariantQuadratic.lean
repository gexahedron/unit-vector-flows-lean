module

public import JainFirst.Pairwise.GenericGraphCirculation
public import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The quadratic at a cubic vertex

The same six Laurent coefficients are used in each order. After clearing
the denominators the two transpositions test the coefficient differences
against the squares of two nonzero edge values. The proof works directly
in the field of the chosen circulation.
-/

@[expose] public noncomputable section

namespace JainFirst.Pairwise.VertexQuadratic

open GenericCirculation

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [CharP K 2]

/-- Evaluation of a binary Laurent polynomial on the six possible degrees.
The first vector gives the inverse monomials, the second the ratios. -/
def sixTerms (a b : Fin 3 → ZMod 2) (x y z : K) : K :=
  let e := ZMod.castHom (dvd_refl 2) K
  e (a 0) / x + e (a 1) / y + e (a 2) / z +
    e (b 0) * x / (y * z) + e (b 1) * y / (x * z) + e (b 2) * z / (x * y)

private theorem clear_denominators (a b : Fin 3 → ZMod 2)
    {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x + y = z) :
    let e := ZMod.castHom (dvd_refl 2) K
    x * y * z * sixTerms a b x y z =
      e (a 1 + b 0 + b 2) * x ^ 2 + e (a 0 + a 1 + a 2) * x * y +
      e (a 0 + b 1 + b 2) * y ^ 2 := by
  let e := ZMod.castHom (dvd_refl 2) K
  calc
    _ = e (a 0) * y * z + e (a 1) * x * z + e (a 2) * x * y +
        e (b 0) * x ^ 2 + e (b 1) * y ^ 2 + e (b 2) * z ^ 2 := by
      unfold sixTerms
      dsimp only [e]
      field_simp
    _ = _ := by
      rw [← h, CharTwo.add_sq]
      simp only [e, map_add]
      ring

private theorem fixed_binary_quadratic {x y : K} (hx : x ≠ 0) (hs : x + y ≠ 0)
    (A B C : K) (hA : A = 0 ∨ A = 1)
    (hswap : A * x ^ 2 + B * x * y + C * y ^ 2 = A * y ^ 2 + B * y * x + C * x ^ 2)
    (hshift : A * x ^ 2 + B * x * y + C * y ^ 2 =
      A * x ^ 2 + B * x * (x + y) + C * (x + y) ^ 2) :
    A * x ^ 2 + B * x * y + C * y ^ 2 ∈ ({0, x ^ 2 + x * y + y ^ 2} : Set K) := by
  have hac : A = C := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (A - C) * (x + y) ^ 2 = 0 from ?_)).resolve_right
      (pow_ne_zero 2 hs)
    calc
      _ = (A * x ^ 2 + B * x * y + C * y ^ 2) -
          (A * y ^ 2 + B * y * x + C * x ^ 2) := by
        rw [CharTwo.add_sq, ← CharTwo.sub_eq_add (x ^ 2) (y ^ 2)]
        ring
      _ = 0 := sub_eq_zero.mpr hswap
  have hbc : B = C := by
    have hzero : (B + C) * x ^ 2 = 0 := by
      calc
        _ = (A * x ^ 2 + B * x * (x + y) + C * (x + y) ^ 2) -
            (A * x ^ 2 + B * x * y + C * y ^ 2) := by
          rw [CharTwo.add_sq]
          ring
        _ = 0 := sub_eq_zero.mpr hshift.symm
    exact sub_eq_zero.mp ((CharTwo.sub_eq_add B C).trans
      ((mul_eq_zero.mp hzero).resolve_right (pow_ne_zero 2 hx)))
  rw [← hac] at hbc
  rw [← hac, hbc]
  rcases hA with hA | hA <;> simp [hA]

/-- Only the values at these three orders are compared. No symmetry of
other coefficient assignments is assumed. -/
theorem invariant_quadratic (a b : Fin 3 → ZMod 2)
    {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x + y = z)
    (h12 : sixTerms a b x y z = sixTerms a b y x z)
    (h23 : sixTerms a b x y z = sixTerms a b x z y) :
    x * y * z * sixTerms a b x y z ∈ ({0, x ^ 2 + x * y + y ^ 2} : Set K) := by
  let e := ZMod.castHom (dvd_refl 2) K
  have hb (t : ZMod 2) : e t = 0 ∨ e t = 1 := by
    fin_cases t
    · exact Or.inl (map_zero e)
    · exact Or.inr (map_one e)
  have h13 : x + z = y := by rw [← h, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have main := clear_denominators a b hx hy hz h
  have f12 := clear_denominators a b hy hx hz ((add_comm y x).trans h)
  have f23 := clear_denominators a b hx hz hy h13
  rw [main]
  apply fixed_binary_quadratic hx (h.symm ▸ hz : x + y ≠ 0) _ _ _ (hb _)
  · rw [← main, ← f12, h12, mul_comm x y]
  · rw [h, ← main, ← f23, h23, mul_right_comm x y z]

/-- Apply the binary calculation to the three nonzero prescribed units
of the very same graph, vertex and incidence enumeration. -/
theorem vertex_numerator {V E : Type} [Fintype E] (G : Graph V E) (hb : G.Bridgeless)
    (v : V) (φ : Fin 3 ≃ G.Incident v)
    (q : Coeff E → Coeff E → Coeff E → Coeff E)
    (support : ∃ a b : Fin 3 → ZMod 2, ∀ x y z : Coeff E,
      x ≠ 0 → y ≠ 0 → z ≠ 0 → q x y z = sixTerms a b x y z) :
    let f := fun i ↦ (circulation G hb (φ i).val.1 : Coeff E)
    q (f 0) (f 1) (f 2) = q (f 1) (f 0) (f 2) →
    q (f 0) (f 1) (f 2) = q (f 0) (f 2) (f 1) →
    f 0 * f 1 * f 2 * q (f 0) (f 1) (f 2) ∈
      ({0, f 0 ^ 2 + f 0 * f 1 + f 1 ^ 2} : Set (Coeff E)) := by
  intro f h12 h23
  have hf (i : Fin 3) : f i ≠ 0 := (circulation G hb (φ i).val.1).ne_zero
  have hc : ∑ i, f i = 0 := circulation_vertex G hb v φ
  rw [Fin.sum_univ_three] at hc
  have h : f 0 + f 1 = f 2 := by
    simpa only [CharTwo.neg_eq] using (add_eq_zero_iff_eq_neg.mp hc)
  obtain ⟨a, b, hs⟩ := support
  rw [hs _ _ _ (hf 0) (hf 1) (hf 2)] at h12 h23 ⊢
  rw [hs _ _ _ (hf 1) (hf 0) (hf 2)] at h12
  rw [hs _ _ _ (hf 0) (hf 2) (hf 1)] at h23
  exact invariant_quadratic a b (hf 0) (hf 1) (hf 2) h h12 h23

end JainFirst.Pairwise.VertexQuadratic

module

public import JainFirst.TrineFloerWeights
public import JainFirst.J0TriangleIntersections
public import JainFirst.CyclicDeformation
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # One-sided parallel transport on the four trine chords -/

@[expose] public noncomputable section
open CategoryTheory
open scoped DualNumber

namespace JainFirst.Unconditional.PSS

variable {k : Type} [Field k] [CharP k 2]

/-- Holonomy on the labelled side of the strip, after choosing endpoint frames. -/
def pathWeight (bit : Bool) : DualNumber k := if bit then 1 + ε else 1

theorem pathWeight_xor (s t : Bool) :
    pathWeight (k := k) (s.xor t) = pathWeight s * pathWeight t := by
  cases s <;> cases t <;> apply TrivSqZeroExt.ext <;> simp [pathWeight, CharTwo.add_self_eq_zero]

theorem two_paths_coefficient : pathWeight (k := k) false + pathWeight true = ε := by
  apply TrivSqZeroExt.ext <;> simp [pathWeight, CharTwo.add_self_eq_zero]

/-- The nontrivial loop bit of a closed trine disc boundary. -/
def discBoundaryBit (B : IntegralTrineRelativeSecondHomology) : Bool :=
  decide (singularHomologyOneIntOfRealProjectiveThree trineHomeomorphRealProjectiveThree
    ((trinePair.singularHomologyδ (ModuleCat.of ℤ ℤ) 2 1).hom B) = 1)

/-- Every Maslov-two disc at the fixed product structure contributes the same holonomy. -/
theorem minimalDisc_bit (u : TrineHolomorphicDisc) (hμ : trineRelativeMaslov u.relClass = 2) :
    discBoundaryBit u.relClass = true := by
  obtain ⟨i, _, hi, _⟩ := u.maslovTwo_unique_simple_collision hμ
  apply decide_eq_true
  rw [hi]
  exact trineDiagonalBasis_boundary_generator i

omit [CharP k 2] in
/-- Difference of the one-sided and ordinary endpoint curvatures, in the dual numbers. -/
theorem mixed_curvature (w : k) :
    pathWeight true * TrivSqZeroExt.inl (M := k) w - TrivSqZeroExt.inl w = (0, w) := by
  apply TrivSqZeroExt.ext
  · change (1 + 0) * w - w = 0
    simp
  · change (1 + 0) * 0 + (0 + 1) * w - 0 = w
    simp

/-- The diagonal exact-local chain equation, in the chosen endpoint frames. -/
theorem adjacent_coefficient (z : DualNumber k) (a b : (DualNumber k)ˣ)
    (chain : z * (a : DualNumber k) = (pathWeight false + pathWeight true) * (b : DualNumber k)) :
    z = ε * (↑(b / a) : DualNumber k) := by
  calc
    z = (z * (a : DualNumber k)) * (↑a⁻¹ : DualNumber k) := by simp [mul_assoc]
    _ = ε * (↑(b / a) : DualNumber k) := by
      rw [chain, two_paths_coefficient, div_eq_mul_inv, Units.val_mul, mul_assoc]

/-- The two components of a mixed coefficient use the very same rigid strips. -/
structure LabelledTrineStrips where
  size : Fin 4 → Fin 4 → ℕ
  relClass : ∀ i j, Fin (size i j) → IntegralTrineRelativeSecondHomology
  boundaryBit : ∀ i j, Fin (size i j) → Bool

variable [IsAlgClosed k] {q : Fin 3 → kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))

def LabelledTrineStrips.coeff (s : LabelledTrineStrips) (i j : Fin 4) : DualNumber k :=
  ∑ r : Fin (s.size i j),
    TrivSqZeroExt.inl (↑(Additive.toMul (β.evaluate (s.relClass i j r)) : kˣ) : k) *
      pathWeight (s.boundaryBit i j r)

local notation "V" => Fin 4 →₀ k
local notation "chord" => Finsupp.basisSingleOne (R := k) (ι := Fin 4)

/-- The ordinary part is the differential of the chosen local Floer data.
The mixed boundary identity and the three exact-local leading coefficients
are the outstanding geometric comparisons for those same strips. -/
def MixedTrineStrips (w : k) (D : Module.End k V) : Prop :=
  ∃ (s : LabelledTrineStrips) (Q : Module.End k V) (a : Fin 4 → (DualNumber k)ˣ),
    let L : DualNumber (Module.End k V) := (D,Q)
    (∀ i j, s.coeff β i j = (D (chord i) j, Q (chord i) j)) ∧
    (let bubble := pathWeight true * TrivSqZeroExt.inl (M := k) w - TrivSqZeroExt.inl w
     L * L = (bubble.fst • 1, bubble.snd • 1)) ∧
    (∀ j, (s.coeff β 0 j).fst = 0) ∧
    (∀ i : Fin 3, s.coeff β i.castSucc i.succ * (a i.castSucc : DualNumber k) =
      (pathWeight false + pathWeight true) * (a i.succ : DualNumber k)) ∧
    ∀ (i : Fin 3) (j : Fin 4), i.succ < j → s.coeff β i.castSucc j = 0

/-- The weighted curvature is zero on the graph lift. The specialized differential
commutes with its first-order part and kills a cyclic basis, so all four columns vanish. -/
theorem MixedTrineStrips.differential_zero {w : k} {D : Module.End k V}
    (h : MixedTrineStrips β w D) (hw : w = 0) : D = 0 := by
  obtain ⟨s, Q, a, coeff, square, bottom, adjacent, above⟩ := h
  let : CharP (Module.End k V) 2 :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k V)).injective 2
  let L : DualNumber (Module.End k V) := (D,Q)
  have hb : pathWeight true * TrivSqZeroExt.inl (M := k) w - TrivSqZeroExt.inl w = 0 :=
    (mixed_curvature w).trans (by subst w; rfl)
  let scalar (x : DualNumber k) : DualNumber (Module.End k V) := (x.fst • 1, x.snd • 1)
  have hz : scalar 0 = 0 := by apply TrivSqZeroExt.ext <;> simp [scalar]
  have sq : L * L = 0 := square.trans ((congrArg scalar hb).trans hz)
  have comm := CyclicDeformation.commute_of_dual_square_zero L sq
  let residue : DualNumber k →* k :=
    { toFun := TrivSqZeroExt.fst, map_one' := rfl, map_mul' := TrivSqZeroExt.fst_mul }
  let u (i : Fin 3) := Units.map residue (a i.succ / a i.castSucc)
  apply CyclicDeformation.eq_zero_of_unit_raising_basis chord D Q u (fun v => DFunLike.congr_fun comm v)
  · ext j
    rw [Finsupp.zero_apply]
    exact (congrArg TrivSqZeroExt.fst (coeff 0 j)).symm.trans (bottom j)
  · intro i
    apply (Module.Basis.mem_span_image _).mpr
    intro j hj
    change j ∈ (Q (chord i.castSucc) - (u i : k) • chord i.succ).support at hj
    change j.val ≤ i.val
    by_contra! h
    apply Finsupp.mem_support_iff.mp hj
    have qcoeff := (congrArg TrivSqZeroExt.snd (coeff i.castSucc j)).symm
    rcases eq_or_lt_of_le (show i.succ ≤ j from h) with rfl | lt
    · have value := adjacent_coefficient _ _ _ (adjacent i)
      have lead : Q (chord i.castSucc) i.succ = (u i : k) := by
        change _ = (↑(a i.succ / a i.castSucc) : DualNumber k).fst
        simpa [TrivSqZeroExt.snd_mul] using qcoeff.trans (congrArg TrivSqZeroExt.snd value)
      rw [Finsupp.sub_apply, lead]
      simp
    · have high : Q (chord i.castSucc) j = 0 := qcoeff.trans (congrArg TrivSqZeroExt.snd (above i j lt))
      rw [Finsupp.sub_apply, high]
      simp [Finsupp.single_eq_of_ne lt.ne']

end JainFirst.Unconditional.PSS

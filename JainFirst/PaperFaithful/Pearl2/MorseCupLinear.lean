module

public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveSigns
public import Mathlib.Data.Fin.Rev
import all TauCeti.Geometry.Manifold.Projectivization.Map
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# One fixed projective flag model for the cup coefficients

In coefficient coordinates, evaluate cubic polynomials at 0,1,2,3. The first
input flag kills the first `i` values; the second kills the last `j` values;
the output flag restricts the degree to `z = i + j`. The resulting polynomial
line is the product of the prescribed linear factors. It is nonzero at both
required remaining endpoints and has nonzero leading coefficient.

The three flags are fixed independently of the degrees. The following count is
of the actual real projective incidence fibre, with an exhaustive unique point.
Transport to actual Morse flow cells is in `MorseCup`; native pearl Y-tree
realization is a separate comparison.
-/

public noncomputable section

open Function Projectivization Set TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.Cup

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- LI02/AD04, adaptation. The actual invertible evaluation map for cubic
polynomials at the four distinct real nodes 0,1,2,3, with its explicit inverse. -/
@[expose] def vandermonde : (Fin 4 → ℝ) ≃ₗ[ℝ] Fin 4 → ℝ where
  toFun a := ![a 0, a 0 + a 1 + a 2 + a 3,
    a 0 + 2 * a 1 + 4 * a 2 + 8 * a 3, a 0 + 3 * a 1 + 9 * a 2 + 27 * a 3]
  invFun v := ![v 0, (-11 * v 0 + 18 * v 1 - 9 * v 2 + 2 * v 3) / 6,
    (2 * v 0 - 5 * v 1 + 4 * v 2 - v 3) / 2,
    (-v 0 + 3 * v 1 - 3 * v 2 + v 3) / 6]
  left_inv a := by ext k; fin_cases k <;> simp <;> ring
  right_inv v := by ext k; fin_cases k <;> simp <;> ring
  map_add' a b := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r a := by ext k; fin_cases k <;> simp <;> ring

/-- CE01/LI02, construction-existence. The actual smooth projective
Vandermonde coordinate change, not a postulated flag identification. -/
@[expose] def valueDiffeomorph :
    ℙ ℝ (Fin 4 → ℝ) ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ ℙ ℝ (Fin 4 → ℝ) :=
  mapDiffeomorph vandermonde ∞

/-- LI02/AD04, adaptation. Reverse the four actual value coordinates. -/
@[expose] def reverseValues : (Fin 4 → ℝ) ≃ₗ[ℝ] Fin 4 → ℝ :=
  LinearEquiv.funCongrLeft ℝ ℝ Fin.revPerm

/-- CE01/LI02, construction-existence. The opposite value flag is another
fixed actual smooth projective coordinate change. -/
@[expose] def reverseValueDiffeomorph :
    ℙ ℝ (Fin 4 → ℝ) ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ ℙ ℝ (Fin 4 → ℝ) :=
  mapDiffeomorph (vandermonde.trans reverseValues) ∞

/-- LI02/AD04, adaptation. The actual three fixed projective flag conditions:
two stable flag cells and one opposite, output flag cell. -/
@[expose] def FlagCondition (i j z : Fin 4) (p : ℙ ℝ (Fin 4 → ℝ)) : Prop :=
  (valueDiffeomorph p ∈ affineOpen i ∧
    ∀ b : Fin 4, b < i → valueDiffeomorph p ∉ affineOpen b) ∧
  (reverseValueDiffeomorph p ∈ affineOpen j ∧
    ∀ b : Fin 4, b < j → reverseValueDiffeomorph p ∉ affineOpen b) ∧
  (p ∈ affineOpen z ∧ ∀ b : Fin 4, z < b → p ∉ affineOpen b)

/-- LI02/AD04, adaptation. The exact homogeneous-coordinate equations of
the same actual projective flag fibre. -/
@[expose] def LinearCondition (i j z : Fin 4) (a : Fin 4 → ℝ) : Prop :=
  ((vandermonde a) i ≠ 0 ∧ ∀ b : Fin 4, b < i → (vandermonde a) b = 0) ∧
  ((vandermonde a) j.rev ≠ 0 ∧ ∀ b : Fin 4, b < j → (vandermonde a) b.rev = 0) ∧
  (a z ≠ 0 ∧ ∀ b : Fin 4, z < b → a b = 0)

/-- LI02/AD04, adaptation. Projectivization retains precisely the displayed
coordinate equations, including every nonvanishing open-cell requirement. -/
theorem flagCondition_mk_iff (i j z : Fin 4) (a : Fin 4 → ℝ) (ha : a ≠ 0) :
    FlagCondition i j z (mk ℝ a ha) ↔ LinearCondition i j z a := by
  simp only [FlagCondition, valueDiffeomorph, reverseValueDiffeomorph,
    coe_mapDiffeomorph, map_mk, mk_mem_affineOpen_iff, not_not, LinearCondition,
    LinearEquiv.coe_coe, LinearEquiv.trans_apply, reverseValues, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Fin.revPerm_apply]

/-- LI02/AD04, adaptation. Coefficients of the monic polynomial whose roots
are the first `i` and last `j` evaluation nodes. Only degree-compatible pairs
are used; the other entries have no incidence assertion. -/
@[expose] def polynomialCoefficients (i j : Fin 4) : Fin 4 → ℝ :=
  match i.val, j.val with
  | 0, 0 => ![1, 0, 0, 0]
  | 1, 0 => ![0, 1, 0, 0]
  | 2, 0 => ![0, -1, 1, 0]
  | 3, 0 => ![0, 2, -3, 1]
  | 0, 1 => ![-3, 1, 0, 0]
  | 0, 2 => ![6, -5, 1, 0]
  | 0, 3 => ![-6, 11, -6, 1]
  | 1, 1 => ![0, -3, 1, 0]
  | 1, 2 => ![0, 6, -5, 1]
  | 2, 1 => ![0, 3, -4, 1]
  | _, _ => 0

/-- LI02/AD04, adaptation. The explicit coefficient vector is monic of the
required degree; no nonzero-existence premise is assumed. -/
theorem polynomialCoefficients_leading (i j z : Fin 4) (h : i.val + j.val = z.val) :
    polynomialCoefficients i j z = 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases z <;>
    norm_num [polynomialCoefficients] at *

/-- LI02/AD04, adaptation. The explicit polynomial line satisfies all three
open flag-cell conditions, for every degree-compatible triple. -/
theorem polynomialCoefficients_condition (i j z : Fin 4) (h : i.val + j.val = z.val) :
    LinearCondition i j z (polynomialCoefficients i j) := by
  fin_cases i <;> fin_cases j <;> fin_cases z <;>
    norm_num [LinearCondition, polynomialCoefficients, vandermonde,
      Fin.forall_fin_succ] at *
  all_goals rfl

/-- LI02/AD04, adaptation. Even before the open-cell conditions, the full
homogeneous solution space is the single explicit polynomial line. -/
theorem linearEquations_eq_smul (i j z : Fin 4) (h : i.val + j.val = z.val)
    (a : Fin 4 → ℝ)
    (hl : ∀ b : Fin 4, b < i → (vandermonde a) b = 0)
    (hr : ∀ b : Fin 4, b < j → (vandermonde a) b.rev = 0)
    (hc : ∀ b : Fin 4, z < b → a b = 0) :
    a = a z • polynomialCoefficients i j := by
  fin_cases i <;> fin_cases j <;> fin_cases z <;> norm_num at h
  all_goals
    simp only [Fin.forall_fin_succ] at hl hr hc
    norm_num [vandermonde] at hl hr hc
    ext b
    fin_cases b <;> simp [polynomialCoefficients, Pi.smul_apply, smul_eq_mul] <;> linarith

/-- LI02/AD04, adaptation. The actual open flag equations have no additional
projective solutions beyond that polynomial line. -/
theorem linearCondition_eq_smul (i j z : Fin 4) (h : i.val + j.val = z.val)
    (a : Fin 4 → ℝ) (ha : LinearCondition i j z a) :
    a = a z • polynomialCoefficients i j :=
  linearEquations_eq_smul i j z h a ha.1.2 ha.2.1.2 ha.2.2.2

/-- LI02/AD04, adaptation. The actual linear equations defining the closed
flag intersection. Inactive coordinates are zero rows, rather than extra
equations. Its rank records the independent incidence conditions. -/
@[expose] def constraintMap (i j z : Fin 4) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) × (Fin 4 → ℝ) × (Fin 4 → ℝ) where
  toFun a := (fun b ↦ if b < i then (vandermonde a) b else 0,
    (fun b ↦ if b < j then (vandermonde a) b.rev else 0),
    fun b ↦ if z < b then a b else 0)
  map_add' a b := by
    ext k <;> by_cases hi : k < i <;> by_cases hj : k < j <;> by_cases hz : z < k <;>
      simp [hi, hj, hz, map_add]
  map_smul' r a := by
    ext k <;> by_cases hi : k < i <;> by_cases hj : k < j <;> by_cases hz : z < k <;>
      simp [hi, hj, hz, map_smul, smul_eq_mul]

private theorem mem_constraintMap_ker_iff (i j z : Fin 4) (a : Fin 4 → ℝ) :
    a ∈ (constraintMap i j z).ker ↔
      (∀ b : Fin 4, b < i → (vandermonde a) b = 0) ∧
      (∀ b : Fin 4, b < j → (vandermonde a) b.rev = 0) ∧
      (∀ b : Fin 4, z < b → a b = 0) := by
  constructor
  · intro ha
    have he := LinearMap.mem_ker.1 ha
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · simpa [constraintMap, hb] using congrArg (fun v ↦ v.1 b) he
    · simpa [constraintMap, hb] using congrArg (fun v ↦ v.2.1 b) he
    · simpa [constraintMap, hb] using congrArg (fun v ↦ v.2.2 b) he
  · rintro ⟨hl, hr, hc⟩
    apply LinearMap.mem_ker.2
    ext b <;> by_cases hi : b < i <;> by_cases hj : b < j <;> by_cases hz : z < b <;>
      simp [constraintMap, hi, hj, hz, hl, hr, hc]

/-- LI02/AD04, adaptation. The kernel of the actual flag-equation map is
exactly the explicit polynomial line, including at its zero vector. -/
theorem constraintMap_ker (i j z : Fin 4) (h : i.val + j.val = z.val) :
    (constraintMap i j z).ker = Submodule.span ℝ {polynomialCoefficients i j} := by
  apply le_antisymm
  · intro a ha
    obtain ⟨hl, hr, hc⟩ := (mem_constraintMap_ker_iff i j z a).1 ha
    exact Submodule.mem_span_singleton.2
      ⟨a z, (linearEquations_eq_smul i j z h a hl hr hc).symm⟩
  · apply Submodule.span_le.2
    intro a ha
    obtain rfl := Set.mem_singleton_iff.1 ha
    have hp := polynomialCoefficients_condition i j z h
    exact (mem_constraintMap_ker_iff i j z _).2 ⟨hp.1.2, hp.2.1.2, hp.2.2.2⟩

/-- LI02/AD04, adaptation. There are exactly three independent actual
linear incidence conditions in the four-dimensional homogeneous space.
This is the concrete linear rank calculation behind the isolated flag point. -/
theorem constraintMap_rank (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Module.finrank ℝ (constraintMap i j z).range = 3 := by
  have hne : polynomialCoefficients i j ≠ 0 := by
    intro hz
    have he := congrFun hz z
    rw [polynomialCoefficients_leading i j z h] at he
    exact one_ne_zero he
  have hk : Module.finrank ℝ (constraintMap i j z).ker = 1 := by
    rw [constraintMap_ker i j z h]
    exact finrank_span_singleton hne
  have hd := (constraintMap i j z).finrank_range_add_finrank_ker
  rw [hk, Module.finrank_fin_fun] at hd
  omega

/-- CE01/LI02, construction-existence. The distinguished actual projective
point of the three fixed flag cells in compatible degrees. -/
def flagPoint (i j z : Fin 4) (h : i.val + j.val = z.val) : ℙ ℝ (Fin 4 → ℝ) :=
  mk ℝ (polynomialCoefficients i j) (by
    intro hz
    have he := congrFun hz z
    rw [polynomialCoefficients_leading i j z h] at he
    exact one_ne_zero he)

/-- LI02/AD04, adaptation. The constructed actual point lies in the full
actual projective incidence fibre, including all open conditions. -/
theorem flagPoint_mem (i j z : Fin 4) (h : i.val + j.val = z.val) :
    FlagCondition i j z (flagPoint i j z h) :=
  (flagCondition_mk_iff i j z _ _).2 (polynomialCoefficients_condition i j z h)

/-- LI02/AD04, adaptation. Every actual projective incidence point is the
constructed one; no parity or fundamental-class comparison is a premise. -/
theorem flagCondition_unique (i j z : Fin 4) (h : i.val + j.val = z.val)
    (p : ℙ ℝ (Fin 4 → ℝ)) (hp : FlagCondition i j z p) : p = flagPoint i j z h := by
  induction p using ind with | h a ha =>
  have he := linearCondition_eq_smul i j z h a ((flagCondition_mk_iff i j z a ha).1 hp)
  apply (mk_eq_mk_iff' ℝ _ _ _ _).2
  exact ⟨a z, he.symm⟩

/-- LI02/AD04, adaptation. The actual fixed-three-flag incidence fibre has
exactly one actual point in every compatible degree. -/
@[instance_reducible] def flagFibreUnique (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Unique {p : ℙ ℝ (Fin 4 → ℝ) // FlagCondition i j z p} where
  default := ⟨flagPoint i j z h, flagPoint_mem i j z h⟩
  uniq p := Subtype.ext (flagCondition_unique i j z h p.val p.property)

/-- LI02/AD04, adaptation. Its integer cardinality is one, from the full
exhaustive actual projective fibre, before any characteristic-two reduction. -/
theorem card_flagFibre (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Nat.card {p : ℙ ℝ (Fin 4 → ℝ) // FlagCondition i j z p} = 1 := by
  let := flagFibreUnique i j z h
  simp

end JainFirst.PaperFaithful.Pearl2.Cup

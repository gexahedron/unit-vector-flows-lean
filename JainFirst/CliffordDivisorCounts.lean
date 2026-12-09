module

public import JainFirst.CliffordQuantumJacobian
public import JainFirst.EquatorTorusWeights
import all JainFirst.CliffordQuantumJacobian
import all JainFirst.EquatorJacobian
import all JainFirst.EquatorTorusHomology
import all JainFirst.EquatorTorusWeights

/-!
# Divisor contributions and the length-zero closed-open normalization

The existing boundary-evaluation fibre of every basic hemisphere consists of one point.
Multiplying its universal weight by its relative intersection number with a pole divisor
therefore selects exactly that hemisphere. This is a fully proved calculation using the
project's actual moduli quotient, relative classes, and weights.

`DivisorDiscFormula` is the explicit OPEN geometric premise: the image under the actual
closed-open map of the point class is the sum of these intersection-weighted counts.
It is the divisor insertion assertion of Smith, Appendix C.3, and [57], Section 2.3.
The interior marked point maps to a factor pole divisor, not to a point of the entire
ambient product when there is more than one factor.
The boundary-evaluation calculation alone does not construct the closed-open map, its
interior insertion moduli, its algebra law, or the geometric torus/Koszul comparison.
No such result is a field of a new structure here.

For a factor there are two divisors representing the point class. Their images are
`zᵢ` and `qᵢ/zᵢ`, respectively. Their DIFFERENCE is `∂_{log zᵢ}W`, which is zero in the
Jacobian. In characteristic two this difference is also their sum; the individual images
are still `zᵢ`, not the derivative. Signs outside characteristic two require the standard
spin orientation whose two basic evaluation degrees are `+1`.
-/

public noncomputable section

open JainFirst.EquatorJacobian JainFirst.EquatorTorusDisc JainFirst.Floer
open scoped BigOperators

namespace JainFirst.CliffordClosedOpen

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {n : ℕ}

local notation "S" => Laurent (Fin n) K

/-- The cardinal of the actual boundary-evaluation fibre, independent of a chosen
`Fintype` instance. This is the fibre used in `equatorWeightedDiscCount`. -/
def hemisphereFibreCard (v : Fin n × Bool) (p : Fin n → Circle) : ℕ :=
  Nat.card {m : MarkedHemisphereModuli v // hemisphereEvaluationEquiv v m = p}

/-- The integrated evaluation-fibre equivalence makes every basic count equal to one. -/
@[simp] theorem hemisphereFibreCard_eq_one (v : Fin n × Bool) (p : Fin n → Circle) :
    hemisphereFibreCard v p = 1 := by
  exact (Nat.card_congr (hemisphereEvaluationFibreEquiv v p : _ ≃ PUnit.{1})).trans (by simp)

/-- The universal boundary-evaluation count with the relative intersection multiplicity
of the divisor `d`. An interior divisor insertion is the separate geometric premise below. -/
def universalDivisorDiscCount (q : Fin n → K) (p : Fin n → Circle)
    (d : Fin n × Bool) : S :=
  ∑ v : Fin n × Bool, hemisphereFibreCard v p •
    (torusHemisphereDegree d (hemisphereClass v) : ℤ) •
      equatorUniversalHemisphereWeight q v

/-- The divisor count selects precisely its dual hemisphere class. -/
theorem universalDivisorDiscCount_eq_weight (q : Fin n → K) (p : Fin n → Circle)
    (d : Fin n × Bool) :
    universalDivisorDiscCount q p d = equatorUniversalHemisphereWeight q d := by
  classical
  rw [universalDivisorDiscCount]
  rw [Finset.sum_eq_single d]
  · rw [hemisphereFibreCard_eq_one, one_nsmul]
    erw [torusHemisphereDegree_hemisphereClass]
    simp
  · intro v _ hv
    rw [hemisphereFibreCard_eq_one, one_nsmul]
    erw [torusHemisphereDegree_hemisphereClass]
    simp [Ne.symm hv]
  · simp

/-- Insertion at the inner pole contributes the positive Laurent coordinate. -/
@[simp] theorem universalDivisorDiscCount_inner (q : Fin n → K) (p : Fin n → Circle)
    (i : Fin n) :
    universalDivisorDiscCount q p (i, false) = (laurentCoordinate (K := K) i).val := by
  rw [universalDivisorDiscCount_eq_weight]
  rfl

/-- Insertion at the outer pole contributes the weighted inverse Laurent coordinate. -/
@[simp] theorem universalDivisorDiscCount_outer (q : Fin n → K) (p : Fin n → Circle)
    (i : Fin n) :
    universalDivisorDiscCount q p (i, true) =
      algebraMap K S (q i) * ((laurentCoordinate (K := K) i)⁻¹).val := by
  rw [universalDivisorDiscCount_eq_weight]
  rfl

/-- The two representatives of the point class give the same Jacobian class. -/
theorem universalDivisorDiscCount_class (q : Fin n → K) (p : Fin n → Circle)
    (d : Fin n × Bool) :
    Ideal.Quotient.mk (laurentCriticalIdeal q) (universalDivisorDiscCount q p d) =
      jacobianCoordinate q d.1 := by
  rcases d with ⟨i, b⟩
  cases b
  · rw [universalDivisorDiscCount_inner]
    rfl
  · rw [universalDivisorDiscCount_outer]
    exact (jacobianCoordinate_eq_inverseWeight q i).symm

/-- The logarithmic derivative is the difference of the two divisor contributions. -/
theorem divisorCount_difference_eq_logarithmicDerivative (q : Fin n → K)
    (p : Fin n → Circle) (i : Fin n) :
    universalDivisorDiscCount q p (i, false) - universalDivisorDiscCount q p (i, true) =
      (laurentCoordinate (K := K) i).val * laurentPartial i (laurentPotential q) := by
  rw [universalDivisorDiscCount_inner, universalDivisorDiscCount_outer,
    logarithmicDerivative_potential, logarithmicEquation]
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- Summing the two divisor contributions in each factor recovers the existing universal
potential, which the integrated weighted disc count evaluates at every local system. -/
theorem sum_universalDivisorDiscCount (q : Fin n → K) (p : Fin n → Circle) :
    (∑ d : Fin n × Bool, universalDivisorDiscCount q p d) = laurentPotential q := by
  simp_rw [universalDivisorDiscCount_eq_weight]
  exact sum_equatorUniversalHemisphereWeight q

/-- The divisor contributions sum to precisely the potential whose evaluation is the
integrated geometric weighted hemisphere count. -/
theorem weightedDiscCount_eq_evaluation_divisorCounts (q z : Fin n → Kˣ)
    (p : Fin n → Circle) :
    equatorWeightedDiscCount q z p = evaluation z
      (∑ d : Fin n × Bool, universalDivisorDiscCount (fun i ↦ (q i : K)) p d) := by
  rw [sum_universalDivisorDiscCount]
  exact equatorWeightedDiscCount_eq_evaluation_laurentPotential q z p

/-- The OPEN geometric divisor insertion formula for the actual length-zero map, already
expressed in the Laurent Jacobian. Both pole divisors represent `pointClass q i`.
The sum uses the existing moduli fibres and complex-oriented relative intersections.
This premise is Smith's divisor-disc formula, not an assertion of bijectivity. -/
def DivisorDiscFormula (q : Fin n → K) (p : Fin n → Circle)
    (CO : SphereQuantumPresentation q → LaurentJacobian q) : Prop :=
  ∀ d : Fin n × Bool, CO (pointClass q d.1) =
    Ideal.Quotient.mk (laurentCriticalIdeal q) (universalDivisorDiscCount q p d)

/-- The precise geometric count premise is equivalent to the positive-divisor generator
normalization, because the two computed divisor contributions agree in the Jacobian. -/
theorem divisorDiscFormula_iff_normalization (q : Fin n → K) (p : Fin n → Circle)
    (CO : SphereQuantumPresentation q → LaurentJacobian q) :
    DivisorDiscFormula q p CO ↔ ∀ i, CO (pointClass q i) = jacobianCoordinate q i := by
  simp_rw [DivisorDiscFormula, universalDivisorDiscCount_class]
  exact ⟨fun h i ↦ h (i, false), fun h d ↦ h d.1⟩

/-- The count premise supplies the older `CliffordLengthZeroNormalization` card for the
actual cohomology map and an explicitly supplied Laurent Jacobian identification. -/
theorem cliffordLengthZeroNormalization_of_divisorDiscFormula (q : Fin n → K)
    (p : Fin n → Circle) (C : LaurentTorusComplex (Fin n) K)
    (co : SphereQuantumPresentation q → C.homology 0)
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (hcount : DivisorDiscFormula q p (identify ∘ co)) :
    CliffordLengthZeroNormalization q C co identify :=
  (divisorDiscFormula_iff_normalization q p (identify ∘ co)).mp hcount

/-- Proposition C.7 in the given presentations, conditional only on the actual divisor
formula for the supplied algebra map. The remaining geometric algebra law is visible in
the `AlgHom` type; it is not inferred from counts with one boundary marked point. -/
theorem closedOpen_bijective_of_divisorDiscFormula (q : Fin n → K)
    (hq : ∀ i, q i ≠ 0) (p : Fin n → Circle)
    (CO : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hcount : DivisorDiscFormula q p CO) : Function.Bijective CO :=
  closedOpen_bijective_of_normalization hq CO
    ((divisorDiscFormula_iff_normalization q p CO).mp hcount)

end JainFirst.CliffordClosedOpen

module

public import JainFirst.PaperFaithful.Pearl2.CliffordProductMarked
public import JainFirst.PaperFaithful.Pearl.Torus
import all JainFirst.PaperFaithful.Pearl2.CliffordProductMarked

/-!
# Actual Maslov-two Clifford incidence against product Morse cells

Choose distinct maximum and minimum points on each circle. The stable cell of a
maximum and the unstable cell of a minimum are singletons; the other two cells are
their complementary punctured circles. With these explicit product cells, a rigid
two-marked hemisphere can only remove its active coordinate from the Morse index
subset. Its two evaluations are then forced to be the two critical product points.
The exhaustive actual-disc evaluation equivalence gives integer incidence one.

The resulting weighted Maslov-two matrix is computed before any critical-point
cancellation. The identification of the displayed cells with native chosen Morse
flow cells, and the absence of additional multi-disc pearls in a native product
model, are separate obligations; no full native unary matrix is asserted here.
-/

public noncomputable section

open JainFirst.EquatorTorusDisc
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n : ℕ}

/-- AD08, adaptation. The explicit product critical point indexed by the subset of
maximum coordinates. -/
def cliffordCriticalPoint (maximum minimum : Circle) (S : Finset (Fin n)) : Fin n → Circle :=
  fun j ↦ if j ∈ S then maximum else minimum

/-- AD08, adaptation. Stable product-cell incidence at the input mark: a maximum
coordinate is fixed, while a minimum coordinate avoids the maximum. -/
def CliffordInputCell (maximum : Circle) (S : Finset (Fin n)) (p : Fin n → Circle) : Prop :=
  ∀ j, if j ∈ S then p j = maximum else p j ≠ maximum

/-- AD08, adaptation. Unstable product-cell incidence at the output mark: a minimum
coordinate is fixed, while a maximum coordinate avoids the minimum. -/
def CliffordOutputCell (minimum : Circle) (T : Finset (Fin n)) (p : Fin n → Circle) : Prop :=
  ∀ j, if j ∈ T then p j ≠ minimum else p j = minimum

/-- CE04, construction-existence; AD08, adaptation. Actual two-marked product hemisphere orbits
meeting the displayed input and output Morse cells. -/
abbrev CliffordHemisphereIncidence (maximum minimum : Circle) (v : Fin n × Bool)
    (S T : Finset (Fin n)) :=
  {u : ProductTwiceMarkedModuli v //
    CliffordInputCell maximum S (productTwiceMarkedEvaluationEquiv v u).val.1 ∧
      CliffordOutputCell minimum T (productTwiceMarkedEvaluationEquiv v u).val.2}

private theorem erase_subset_of_incidence (maximum minimum : Circle)
    (hne : maximum ≠ minimum) (v : Fin n × Bool) (S T : Finset (Fin n))
    (p : HemisphereEvaluationPairs v) (hin : CliffordInputCell maximum S p.val.1)
    (hout : CliffordOutputCell minimum T p.val.2) : S.erase v.1 ⊆ T := by
  intro j hj
  have hji : j ≠ v.1 := (Finset.mem_erase.mp hj).1
  have hjS := (Finset.mem_erase.mp hj).2
  by_contra hjT
  have hmax : p.val.1 j = maximum := by simpa [CliffordInputCell, hjS] using hin j
  have hmin : p.val.2 j = minimum := by simpa [CliffordOutputCell, hjT] using hout j
  exact hne (hmax.symm.trans ((p.property.1 j hji).trans hmin))

/-- AD08, adaptation. The actual incidence and the rigid Maslov-two dimension equation
force removal of precisely the active hemisphere coordinate. -/
theorem cliffordHemisphereIncidence_removal (maximum minimum : Circle)
    (hne : maximum ≠ minimum) (v : Fin n × Bool) (S T : Finset (Fin n))
    (hdim : T.card + 1 = S.card) (u : CliffordHemisphereIncidence maximum minimum v S T) :
    v.1 ∈ S ∧ T = S.erase v.1 := by
  let p := productTwiceMarkedEvaluationEquiv v u.val
  have hsub := erase_subset_of_incidence maximum minimum hne v S T p u.property.1 u.property.2
  have hi : v.1 ∈ S := by
    by_contra hi
    rw [Finset.erase_eq_of_notMem hi] at hsub
    have hc := Finset.card_le_card hsub
    omega
  refine ⟨hi, (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [Finset.card_erase_of_mem hi]
  omega

private def criticalEvaluationPair (maximum minimum : Circle) (hne : maximum ≠ minimum)
    (v : Fin n × Bool) (S : Finset (Fin n)) (hi : v.1 ∈ S) :
    HemisphereEvaluationPairs v := by
  classical
  refine ⟨(cliffordCriticalPoint maximum minimum S,
    cliffordCriticalPoint maximum minimum (S.erase v.1)), ?_, ?_⟩
  · intro j hj
    simp [cliffordCriticalPoint, Finset.mem_erase, hj]
  · simpa [cliffordCriticalPoint, hi] using hne

private theorem incidence_evaluation_forced (maximum minimum : Circle)
    (hne : maximum ≠ minimum) (v : Fin n × Bool) (S : Finset (Fin n)) (hi : v.1 ∈ S)
    (u : CliffordHemisphereIncidence maximum minimum v S (S.erase v.1)) :
    productTwiceMarkedEvaluationEquiv v u.val =
      criticalEvaluationPair maximum minimum hne v S hi := by
  apply Subtype.ext
  dsimp only [criticalEvaluationPair]
  apply Prod.ext
  · funext j
    by_cases hj : j ∈ S
    · simpa [cliffordCriticalPoint, CliffordInputCell, hj] using u.property.1 j
    · have hji : j ≠ v.1 := fun he ↦ hj (he ▸ hi)
      have hjT : j ∉ S.erase v.1 := fun he ↦ hj (Finset.mem_of_mem_erase he)
      have hout := u.property.2 j
      have he := (productTwiceMarkedEvaluationEquiv v u.val).property.1 j hji
      simpa [cliffordCriticalPoint, hj, CliffordOutputCell, hjT] using he.trans
        (by simpa [CliffordOutputCell, hjT] using hout)
  · funext j
    by_cases hj : j ∈ S.erase v.1
    · have hjS := Finset.mem_of_mem_erase hj
      have hji := (Finset.mem_erase.mp hj).1
      have hin : (productTwiceMarkedEvaluationEquiv v u.val).val.1 j = maximum := by
        simpa [CliffordInputCell, hjS] using u.property.1 j
      have he := (productTwiceMarkedEvaluationEquiv v u.val).property.1 j hji
      simpa [cliffordCriticalPoint, hj] using he.symm.trans hin
    · simpa [cliffordCriticalPoint, CliffordOutputCell, hj] using u.property.2 j

private theorem criticalEvaluationPair_incidence (maximum minimum : Circle)
    (hne : maximum ≠ minimum) (v : Fin n × Bool) (S : Finset (Fin n)) (hi : v.1 ∈ S) :
    CliffordInputCell maximum S (criticalEvaluationPair maximum minimum hne v S hi).val.1 ∧
      CliffordOutputCell minimum (S.erase v.1)
        (criticalEvaluationPair maximum minimum hne v S hi).val.2 := by
  constructor
  · intro j
    dsimp only [criticalEvaluationPair, cliffordCriticalPoint]
    by_cases hj : j ∈ S <;> simp [hj, hne.symm]
  · intro j
    dsimp only [criticalEvaluationPair, cliffordCriticalPoint]
    by_cases hj : j ∈ S.erase v.1 <;> simp [hj, hne]

/-- AD08, adaptation. The actual rigid hemisphere incidence fibre for removal of the
active coordinate consists of exactly one geometric disc orbit. -/
def cliffordHemisphereIncidenceEquiv (maximum minimum : Circle) (hne : maximum ≠ minimum)
    (v : Fin n × Bool) (S : Finset (Fin n)) (hi : v.1 ∈ S) :
    CliffordHemisphereIncidence maximum minimum v S (S.erase v.1) ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ :=
    ⟨(productTwiceMarkedEvaluationEquiv v).symm
      (criticalEvaluationPair maximum minimum hne v S hi), by
      rw [(productTwiceMarkedEvaluationEquiv v).apply_symm_apply]
      exact criticalEvaluationPair_incidence maximum minimum hne v S hi⟩
  left_inv u := Subtype.ext ((productTwiceMarkedEvaluationEquiv v).injective (by
    rw [(productTwiceMarkedEvaluationEquiv v).apply_symm_apply]
    exact (incidence_evaluation_forced maximum minimum hne v S hi u).symm))
  right_inv _ := rfl

/-- AD08, adaptation. The complete actual rigid Maslov-two product-cell incidence
matrix, including emptiness for all entries that do not remove the active coordinate. -/
theorem cliffordHemisphereIncidence_card (maximum minimum : Circle)
    (hne : maximum ≠ minimum) (v : Fin n × Bool) (S T : Finset (Fin n))
    (hdim : T.card + 1 = S.card) :
    Nat.card (CliffordHemisphereIncidence maximum minimum v S T) =
      if v.1 ∈ S ∧ T = S.erase v.1 then 1 else 0 := by
  classical
  by_cases h : v.1 ∈ S ∧ T = S.erase v.1
  · rw [ite_eq_left h, h.2]
    rw [Nat.card_congr (cliffordHemisphereIncidenceEquiv maximum minimum hne v S h.1)]
    simp
  · rw [ite_eq_right h]
    let : IsEmpty (CliffordHemisphereIncidence maximum minimum v S T) :=
      ⟨fun u ↦ h (cliffordHemisphereIncidence_removal maximum minimum hne v S T hdim u)⟩
    simp

/-- AD08, adaptation. Every actual Maslov-two product-cell incidence fibre satisfying
the rigid dimension equation is finite, by the exhaustive geometric computation. -/
theorem cliffordHemisphereIncidence_finite (maximum minimum : Circle)
    (hne : maximum ≠ minimum) (v : Fin n × Bool) (S T : Finset (Fin n))
    (hdim : T.card + 1 = S.card) :
    Finite (CliffordHemisphereIncidence maximum minimum v S T) := by
  classical
  by_cases h : v.1 ∈ S ∧ T = S.erase v.1
  · rw [h.2]
    exact Finite.of_injective
      (cliffordHemisphereIncidenceEquiv maximum minimum hne v S h.1)
      (cliffordHemisphereIncidenceEquiv maximum minimum hne v S h.1).injective
  · let : IsEmpty (CliffordHemisphereIncidence maximum minimum v S T) :=
      ⟨fun u ↦ h (cliffordHemisphereIncidence_removal maximum minimum hne v S T hdim u)⟩
    infer_instance

end JainFirst.PaperFaithful.Pearl2

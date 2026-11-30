module

public import JainFirst.PaperFaithful.Pearl2.CliffordClassSupport
public import JainFirst.PaperFaithful.Pearl2.CliffordCanonical
public import JainFirst.PaperFaithful.Pearl.Torus
public import JainFirst.PSSClassCounts
public import JainFirst.FloerCountData

/-!
# The full Clifford unary matrix from actual native fibre comparisons

The native family is finite, has actual disc components with full integral class
accounting, the individual rigid index equation, and actual gradient/disc traces.
Its zero-class and hemisphere-class fibres must be exhaustively identified with
the fixed actual Morse slices and actual two-marked incidences. Its differential
must be the specified weighted count for the same fixed character.

Those native realization premises imply the predecessor's full unary incidence
formula. No native vanishing or unary-matrix formula is assumed. Constants remain
in the component lists and the native configuration carrier remains unchanged.
-/

public noncomputable section

open CategoryTheory Function TauCeti
open JainFirst.Floer JainFirst.EquatorTorusDisc
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

attribute [local instance] cliffordCircleFinrankFact cliffordCircleCharts
  cliffordCircleManifold

private theorem classCount_of_finite_labels {Λ U I : Type} [AddCommMonoid Λ]
    [Finite U] [Fintype I] (a : U → Λ) (label : I → Λ)
    (hinj : Injective label) (h : ∀ u, ∃ i, label i = a u) :
    modTwoClassCount a =
      ∑ i, AddMonoidAlgebra.single (label i)
        (Nat.card {u : U // a u = label i} : ZMod 2) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext B
  rw [modTwoClassCount_apply]
  simp only [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  by_cases hb : ∃ i, label i = B
  · obtain ⟨i, rfl⟩ := hb
    rw [Finset.sum_eq_single i]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro j _ hji
      have hij := hinj.ne hji
      simp [AddMonoidAlgebra.coeff_single, hij, Ne.symm hij]
    · simp
  · letI : IsEmpty {u : U // a u = B} := ⟨fun u ↦ by
      obtain ⟨i, hi⟩ := h u.val
      exact hb ⟨i, hi.trans u.property⟩⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : label i ≠ B := fun he ↦ hb ⟨i, he⟩
    simp [AddMonoidAlgebra.coeff_single, hi, Ne.symm hi]

private def cliffordClassLabel {n : ℕ} : Option (Fin n × Bool) → EquatorTorusH₂ n
  | none => 0
  | some v => hemisphereClass v

private theorem cliffordClassLabel_injective {n : ℕ} :
    Injective (cliffordClassLabel (n := n)) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some v => exact (cliffordHemisphereClass_ne_zero v h.symm).elim
  | some v =>
    cases b with
    | none => exact (cliffordHemisphereClass_ne_zero v h).elim
    | some w => exact congrArg some (cliffordHemisphereClass_injective h)

private theorem sum_hemisphere_weights {k : Type} [Field k] {n : ℕ}
    (q roots : Fin n → kˣ) (S T : Finset (Fin n)) :
    (∑ v : Fin n × Bool, if v.1 ∈ S ∧ T = S.erase v.1 then
      equatorHemisphereWeight q roots v else 0) =
        ∑ i ∈ S, if T = S.erase i then
          equatorHemisphereWeight q roots (i, false) +
            equatorHemisphereWeight q roots (i, true) else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    (∑ i, ∑ b : Bool, if i ∈ S ∧ T = S.erase i then
        equatorHemisphereWeight q roots (i, b) else 0) =
      ∑ i, if i ∈ S then
        (if T = S.erase i then equatorHemisphereWeight q roots (i, false) +
          equatorHemisphereWeight q roots (i, true) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ S <;> by_cases ht : T = S.erase i <;> simp [hi, ht, add_comm]
    _ = ∑ i ∈ S, if i ∈ S then
        (if T = S.erase i then equatorHemisphereWeight q roots (i, false) +
          equatorHemisphereWeight q roots (i, true) else 0) else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [hi]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [ite_eq_left hi]

/-- CE01/CE04/AD08, adaptation. The full native unary matrix is derived
from actual component, trace and exhaustive geometric fibre realizations.
The actual product field, its vanishing Morse boundary and the actual
hemisphere incidence counts are constructed geometry. The native weighted
count presentation uses the same supplied character and basis throughout. -/
theorem cliffordUnaryIncidence_of_countedGeometricFibres
    {k : Type} [Field k] [CharP k 2] {n : ℕ}
    (maximum : Circle) (q roots : Fin n → kˣ)
    (C : FloerTensor.PeriodicComplex k)
    (basis : ∀ p, Module.Basis (Pearl.CliffordGenerator n p) k (C.X p))
    (U : Finset (Fin n) → Finset (Fin n) → Type)
    [∀ S T, Finite (U S T)] (a : ∀ S T, U S T → EquatorTorusH₂ n)
    (discs : ∀ S T, U S T → List (EquatorTorusDisc n))
    (hclass : ∀ S T c, a S T c = cliffordComponentClass (discs S T c))
    (hdim : ∀ S T c, (T.card : ℤ) + equatorTorusRelativeMaslov n (a S T c) =
      (S.card : ℤ) + 1)
    (htrace : ∀ S T c, CliffordTraceRealization maximum
      (CliffordGeometry.circleField_adapted maximum) (discs S T c) S T)
    (eMorse : ∀ S T, T.card = S.card + 1 →
      {c : U S T // a S T c = 0} ≃ CliffordGeometry.PureFlowFibre maximum S T)
    (eHemisphere : ∀ (v : Fin n × Bool) S T, T.card + 1 = S.card →
      {c : U S T // a S T c = hemisphereClass v} ≃
        CliffordFlowHemisphereIncidence maximum
          (CliffordGeometry.circleField_adapted maximum) v S T)
    (w : EquatorTorusH₂ n →+ Additive kˣ)
    (hweights : ∀ v, (Additive.toMul (w (hemisphereClass v)) : k) =
      equatorHemisphereWeight q roots v)
    (hcount : ∀ p r (S : Pearl.CliffordGenerator n p) (T : Pearl.CliffordGenerator n r),
      (basis r).repr (C.d p r ((basis p) S)) T =
        FloerCountData.weightSpecialization w (modTwoClassCount (a S.val T.val))) :
    Pearl.CliffordUnaryIncidence q roots C basis := by
  classical
  have hsupport (S T : Finset (Fin n)) (c : U S T) :
      ∃ b : Option (Fin n × Bool), cliffordClassLabel b = a S T c := by
    have hu := untouchedCoordinateMonotonicity_of_trace maximum
      (CliffordGeometry.circleField_adapted maximum) (discs S T c) S T (htrace S T c)
    have hi : (T.card : ℤ) +
        equatorTorusRelativeMaslov n (cliffordComponentClass (discs S T c)) =
          (S.card : ℤ) + 1 := by rw [← hclass S T c]; exact hdim S T c
    rcases cliffordUnary_componentClass_support (discs S T c) S T hu hi with hz | ⟨v, hv⟩
    · exact ⟨none, ((hclass S T c).trans hz).symm⟩
    · exact ⟨some v, ((hclass S T c).trans hv).symm⟩
  have hzero (S T : Finset (Fin n)) :
      (Nat.card {c : U S T // a S T c = 0} : ZMod 2) = 0 := by
    by_cases hi : T.card = S.card + 1
    · rw [Nat.card_congr (eMorse S T hi)]
      exact CliffordGeometry.pureFlowFibre_count_zero maximum S T hi
    · letI : IsEmpty {c : U S T // a S T c = 0} := ⟨fun c ↦ hi (by
        have hc := hdim S T c.val
        rw [c.property, map_zero] at hc
        omega)⟩
      simp
  intro p r S T
  rw [hcount]
  have hdecomp := classCount_of_finite_labels (a S.val T.val) cliffordClassLabel
    cliffordClassLabel_injective (hsupport S.val T.val)
  rw [Fintype.sum_option] at hdecomp
  simp only [cliffordClassLabel, hzero, AddMonoidAlgebra.single_zero, zero_add] at hdecomp
  by_cases hi : T.val.card + 1 = S.val.card
  · have hc : modTwoClassCount (a S.val T.val) =
        ∑ v : Fin n × Bool, if v.1 ∈ S.val ∧ T.val = S.val.erase v.1 then
          AddMonoidAlgebra.single (hemisphereClass v) 1 else 0 := by
      rw [hdecomp]
      apply Finset.sum_congr rfl
      intro v _
      rw [Nat.card_congr (eHemisphere v S.val T.val hi),
        cliffordFlowHemisphereIncidence_card maximum
          (CliffordGeometry.circleField_adapted maximum) v S.val T.val hi]
      by_cases hv : v.1 ∈ S.val ∧ T.val = S.val.erase v.1 <;> simp [hv]
    rw [hc, map_sum]
    simp only [map_ite, map_zero, FloerCountData.weightSpecialization_single, map_one,
      one_mul, hweights]
    exact sum_hemisphere_weights q roots S.val T.val
  · have hhem (v : Fin n × Bool) :
        Nat.card {c : U S.val T.val // a S.val T.val c = hemisphereClass v} = 0 := by
      letI : IsEmpty {c : U S.val T.val // a S.val T.val c = hemisphereClass v} :=
        ⟨fun c ↦ hi (by
          have hc := hdim S.val T.val c.val
          rw [c.property, cliffordHemisphereClass_maslov] at hc
          omega)⟩
      simp
    have hc : modTwoClassCount (a S.val T.val) = 0 := by
      rw [hdecomp]
      simp only [hhem, Nat.cast_zero, AddMonoidAlgebra.single_zero, Finset.sum_const_zero]
    rw [hc, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro i his
    have ht : T.val ≠ S.val.erase i := by
      intro he
      apply hi
      rw [he, Finset.card_erase_of_mem his]
      have hp := Finset.card_pos.mpr ⟨i, his⟩
      omega
    simp only [ite_eq_right ht]

end JainFirst.PaperFaithful.Pearl2

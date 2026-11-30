module

public import JainFirst.PaperFaithful.Pearl2.CliffordSupport
import all JainFirst.PaperFaithful.Pearl2.CliffordSupport
import all JainFirst.EquatorTorusDisc
import all JainFirst.EquatorDisc

/-!
# Full integral class support of actual Clifford component lists

Constant components are retained. Zero total Maslov index forces the whole
integral class to vanish, and total Maslov index two forces one hemisphere
class. Combining this with the actual trace bound gives the entire unary class
support. No native configuration is deleted when a component is constant.
-/

public noncomputable section

open JainFirst.EquatorTorusDisc
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

private theorem componentClass_cons (u : EquatorTorusDisc n)
    (us : List (EquatorTorusDisc n)) :
    cliffordComponentClass (u :: us) = u.relClass + cliffordComponentClass us := rfl

/-- AD08, adaptation. Every full actual component list has nonnegative total
Maslov index, including lists containing constant components. -/
theorem cliffordComponentClass_maslov_nonneg (us : List (EquatorTorusDisc n)) :
    0 ≤ (equatorTorusRelativeMaslov n (cliffordComponentClass us) : ℤ) := by
  rw [cliffordComponentClass_maslov]
  exact mul_nonneg (by norm_num) (cliffordTotalDegree_nonneg us)

/-- AD08, adaptation. Zero total Maslov index forces zero full integral class
for an actual component list. No assertion of injectivity on arbitrary relative
classes is used, and no native stabilizer or configuration is removed. -/
theorem cliffordComponentClass_eq_zero_of_maslov_zero (us : List (EquatorTorusDisc n)) :
    (equatorTorusRelativeMaslov n (cliffordComponentClass us) : ℤ) = 0 →
      cliffordComponentClass us = 0 := by
  induction us with
  | nil => simp [cliffordComponentClass]
  | cons u us ih =>
    intro h
    have he : (equatorTorusRelativeMaslov n u.relClass : ℤ) +
        equatorTorusRelativeMaslov n (cliffordComponentClass us) = 0 := by
      simpa only [componentClass_cons, map_add] using h
    have hhead := equatorDisc_maslov_nonneg u
    have htail := cliffordComponentClass_maslov_nonneg us
    let m : ℤ := equatorTorusRelativeMaslov n u.relClass
    let t : ℤ := equatorTorusRelativeMaslov n (cliffordComponentClass us)
    change m + t = 0 at he
    change 0 ≤ m at hhead
    change 0 ≤ t at htail
    have hu : m = 0 := by omega
    have ht : t = 0 := by omega
    rw [componentClass_cons, equatorDisc_class_zero_of_maslov_zero u hu, ih ht, zero_add]

/-- AD08, adaptation. An actual full component list has class zero exactly
when each individual component has class zero. Opposite nonzero kernel classes
cannot cancel within a list of actual holomorphic discs. -/
theorem cliffordComponentClass_zero_iff (us : List (EquatorTorusDisc n)) :
    cliffordComponentClass us = 0 ↔ ∀ u ∈ us, u.relClass = 0 := by
  induction us with
  | nil => simp [cliffordComponentClass]
  | cons u us ih =>
    constructor
    · intro hz
      have hm : (equatorTorusRelativeMaslov n u.relClass : ℤ) +
          equatorTorusRelativeMaslov n (cliffordComponentClass us) = 0 := by
        have h := congrArg (equatorTorusRelativeMaslov n) hz
        simpa only [componentClass_cons, map_add, map_zero] using h
      have hh := equatorDisc_maslov_nonneg u
      have ht := cliffordComponentClass_maslov_nonneg us
      let m : ℤ := equatorTorusRelativeMaslov n u.relClass
      let t : ℤ := equatorTorusRelativeMaslov n (cliffordComponentClass us)
      change m + t = 0 at hm
      change 0 ≤ m at hh
      change 0 ≤ t at ht
      have hm₀ : m = 0 := by omega
      have ht₀ : t = 0 := by omega
      have hu : u.relClass = 0 :=
        equatorDisc_class_zero_of_maslov_zero u hm₀
      have hus : cliffordComponentClass us = 0 :=
        cliffordComponentClass_eq_zero_of_maslov_zero us ht₀
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hu
      · exact ih.mp hus v hv
    · intro h
      rw [componentClass_cons, h u (by simp),
        ih.mpr (fun v hv ↦ h v (List.mem_cons_of_mem u hv)), zero_add]

/-- AD08, adaptation. A class-zero actual product disc is constant on the
entire closed source, not only at its boundary marks. -/
theorem cliffordDisc_constant_of_class_zero (u : EquatorTorusDisc n) (hu : u.relClass = 0) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u.map z = u.map 1 := by
  intro z hz
  funext j
  change u j z = u j (1 : ℂ)
  have hf : (hemisphereDegree false (u j).relClass : ℤ) = 0 := by
    have h := u.degree_relClass (j, false)
    rw [hu, map_zero] at h
    exact h.symm
  have ht : (hemisphereDegree true (u j).relClass : ℤ) = 0 := by
    have h := u.degree_relClass (j, true)
    rw [hu, map_zero] at h
    exact h.symm
  obtain ⟨c, hc⟩ := (u j).exists_eqOn_const hf ht
  have hc₁ : (u j) (1 : ℂ) = (EquatorDisc.const c) (1 : ℂ) := hc (by simp)
  exact (hc hz).trans hc₁.symm

/-- AD08, adaptation. A full actual component list with total Maslov index two
has one of the actual integral hemisphere classes, even when constant components
occur. This is class support, rather than an assumed count formula. -/
theorem cliffordComponentClass_maslovTwo_support (us : List (EquatorTorusDisc n)) :
    (equatorTorusRelativeMaslov n (cliffordComponentClass us) : ℤ) = 2 →
      ∃ v : Fin n × Bool, cliffordComponentClass us = hemisphereClass v := by
  induction us with
  | nil => simp [cliffordComponentClass]
  | cons u us ih =>
    intro h
    by_cases hu : u.relClass = 0
    · have ht : (equatorTorusRelativeMaslov n (cliffordComponentClass us) : ℤ) = 2 := by
        simpa only [componentClass_cons, hu, zero_add] using h
      obtain ⟨v, hv⟩ := ih ht
      exact ⟨v, by rw [componentClass_cons, hu, zero_add, hv]⟩
    · have he : (equatorTorusRelativeMaslov n u.relClass : ℤ) +
          equatorTorusRelativeMaslov n (cliffordComponentClass us) = 2 := by
        simpa only [componentClass_cons, map_add] using h
      have hhead := equatorDisc_two_le_maslov u hu
      have htail := cliffordComponentClass_maslov_nonneg us
      let m : ℤ := equatorTorusRelativeMaslov n u.relClass
      let t : ℤ := equatorTorusRelativeMaslov n (cliffordComponentClass us)
      change m + t = 2 at he
      change 2 ≤ m at hhead
      change 0 ≤ t at htail
      have hm : m = 2 := by omega
      have ht : t = 0 := by omega
      obtain ⟨v, hv⟩ := u.maslov_eq_two_iff.mp hm
      exact ⟨v, by
        rw [componentClass_cons, cliffordComponentClass_eq_zero_of_maslov_zero us ht,
          add_zero, hv]⟩

/-- AD08, adaptation. The actual integral hemisphere class has Maslov index two. -/
theorem cliffordHemisphereClass_maslov (v : Fin n × Bool) :
    (equatorTorusRelativeMaslov n (hemisphereClass v) : ℤ) = 2 := by
  rw [equatorTorusRelativeMaslov_eq_sum]
  change 2 * (∑ w : Fin n × Bool, (torusHemisphereDegree w (hemisphereClass v) : ℤ)) = 2
  have hs : (∑ w : Fin n × Bool, (torusHemisphereDegree w (hemisphereClass v) : ℤ)) = 1 := by
    calc
      _ = ∑ w : Fin n × Bool, if w = v then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        erw [torusHemisphereDegree_hemisphereClass]
      _ = 1 := by simp
  rw [hs]
  norm_num

/-- AD08, adaptation. None of the actual integral hemisphere classes is zero. -/
theorem cliffordHemisphereClass_ne_zero (v : Fin n × Bool) :
    hemisphereClass v ≠ 0 := by
  intro h
  have hm := cliffordHemisphereClass_maslov v
  rw [h, map_zero] at hm
  norm_num at hm

/-- AD08, adaptation. The complete hemisphere labels are distinguished by their
actual integral intersection coordinates, before applying any character. -/
theorem cliffordHemisphereClass_injective :
    Function.Injective (hemisphereClass (n := n)) := by
  intro v w h
  by_contra hne
  have hd := congrArg (fun B ↦ (torusHemisphereDegree v B : ℤ)) h
  erw [torusHemisphereDegree_hemisphereClass v v,
    torusHemisphereDegree_hemisphereClass w v] at hd
  simp [hne] at hd

/-- AD08, adaptation. The actual rigid unary index equation and the proved
untouched-coordinate bound restrict the entire integral component class to zero
or a single hemisphere. Constants remain in the supplied component list. -/
theorem cliffordUnary_componentClass_support (us : List (EquatorTorusDisc n))
    (S T : Finset (Fin n)) (h : UntouchedCoordinateMonotonicity us S T)
    (hdim : (T.card : ℤ) + equatorTorusRelativeMaslov n (cliffordComponentClass us) =
      (S.card : ℤ) + 1) :
    cliffordComponentClass us = 0 ∨
      ∃ v : Fin n × Bool, cliffordComponentClass us = hemisphereClass v := by
  by_cases hz : cliffordComponentClass us = 0
  · exact Or.inl hz
  · right
    have hn := cliffordComponentClass_maslov_nonneg us
    have hb := cliffordUnary_maslov_le_two us S T h hdim
    have he := cliffordComponentClass_maslov us
    have hne : (equatorTorusRelativeMaslov n (cliffordComponentClass us) : ℤ) ≠ 0 :=
      fun hm ↦ hz (cliffordComponentClass_eq_zero_of_maslov_zero us hm)
    let m : ℤ := equatorTorusRelativeMaslov n (cliffordComponentClass us)
    let d : ℤ := cliffordTotalDegree us
    change 0 ≤ m at hn
    change m ≤ 2 at hb
    change m = 2 * d at he
    change m ≠ 0 at hne
    have hm : m = 2 := by omega
    exact cliffordComponentClass_maslovTwo_support us hm

end JainFirst.PaperFaithful.Pearl2

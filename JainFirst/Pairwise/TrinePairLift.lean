module

public import JainFirst.Pairwise.TrineAmbientLift
public import JainFirst.Pairwise.TrineLocalModelNeighborhood

/-! Angular lifts can be chosen in the exact boundary-normal-form domain.
Only the common angle remains unrestricted; the two normal angles stay in
their prescribed short intervals by connectedness. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer
set_option backward.isDefEq.respectTransparency false

private theorem sin_cos_eq_of_exp_eq {a b : ℝ} (h : Circle.exp a=Circle.exp b) :
    Real.cos a=Real.cos b ∧ Real.sin a=Real.sin b := by
  have he := congrArg (fun z : Circle ↦ (z : ℂ)) h
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  constructor
  · simpa only [Circle.coe_exp,Complex.exp_mul_I,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.I_re,
      Complex.ofReal_im,Complex.cos_ofReal_im,Complex.sin_ofReal_im,Complex.I_im,
      mul_zero,zero_mul,sub_zero,add_zero] using hr
  · simpa only [Circle.coe_exp,Complex.exp_mul_I,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.I_re,
      Complex.ofReal_im,Complex.cos_ofReal_im,Complex.sin_ofReal_im,Complex.I_im,
      mul_zero,zero_mul,zero_add,mul_one,add_zero] using hi

/-- The selected triangle branch is a property of the sphere-valued image. -/
theorem secondRelative_eq_of_ambientMap_eq {z w : ambientDomain}
    (h : ambientMap z=ambientMap w) : secondRelative z=secondRelative w := by
  have hq := (ambientMap_fibre_coordinates h).2.2.2.1
  have hc := sin_cos_eq_of_exp_eq hq
  unfold secondRelative
  rw [h]
  ext i
  fin_cases i <;> simp only [rotateVector,Real.cos_neg,Real.sin_neg,hc.1,hc.2]

private theorem continuous_angle_mem_Ioo_of_cos_pos {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] (b : C(A,ℝ)) (a₀ : A)
    (h₀ : b a₀ ∈ Ioo (-Real.pi/2) (Real.pi/2))
    (hc : ∀ a, 0 < Real.cos (b a)) :
    ∀ a, b a ∈ Ioo (-Real.pi/2) (Real.pi/2) := by
  have hp := isPreconnected_range b.continuous
  intro a
  constructor
  · by_contra! h
    have hi : -Real.pi/2 ∈ range b :=
      hp.Icc_subset (mem_range_self a) (mem_range_self a₀) ⟨h,h₀.1.le⟩
    obtain ⟨c,hc'⟩ := hi
    have hh := hc c
    rw [hc',neg_div,Real.cos_neg,Real.cos_pi_div_two] at hh
    exact lt_irrefl _ hh
  · by_contra! h
    have hi : Real.pi/2 ∈ range b :=
      hp.Icc_subset (mem_range_self a₀) (mem_range_self a) ⟨h₀.2.le,h⟩
    obtain ⟨c,hc'⟩ := hi
    have hh := hc c
    rw [hc',Real.cos_pi_div_two] at hh
    exact lt_irrefl _ hh

/-- A continuous lift that starts in the chosen pair branch stays there. -/
theorem ambientMap_lift_mem_pairDomain {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] (v : C(A,ambientDomain)) (a₀ : A)
    (h₀ : v a₀ ∈ pairDomain) (hv : ∀ a, ambientMap (v a) ∈ pairImage) :
    ∀ a, v a ∈ pairDomain := by
  have hphase (a : A) :
      0 < Real.cos (v a).val.2.1.2 ∧ 0 < Real.cos (v a).val.2.2.2 ∧
        0 < secondRelative (v a) 1 := by
    obtain ⟨w,hw,he⟩ := hv a
    have hc := ambientMap_fibre_coordinates he
    refine ⟨?_,?_,?_⟩
    · rw [← (sin_cos_eq_of_exp_eq hc.2.2.2.2.1).1]
      exact Real.cos_pos_of_mem_Ioo (by simpa only [neg_div] using hw.1)
    · rw [← (sin_cos_eq_of_exp_eq hc.2.2.2.2.2).1]
      exact Real.cos_pos_of_mem_Ioo (by simpa only [neg_div] using hw.2.1)
    · rw [← secondRelative_eq_of_ambientMap_eq he]
      exact hw.2.2
  let b : C(A,ℝ) := ⟨fun a ↦ (v a).val.2.1.2, by fun_prop⟩
  let d : C(A,ℝ) := ⟨fun a ↦ (v a).val.2.2.2, by fun_prop⟩
  have hb := continuous_angle_mem_Ioo_of_cos_pos b a₀ h₀.1 (fun a ↦ (hphase a).1)
  have hd := continuous_angle_mem_Ioo_of_cos_pos d a₀ h₀.2.1 (fun a ↦ (hphase a).2.1)
  exact fun a ↦ ⟨hb a,hd a,(hphase a).2.2⟩

/-- Every sphere-valued map in the pair-normal-form image has a continuous
lift in that exact source domain. No normal-angle branch is assumed. -/
theorem exists_pair_ambientMap_lift {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A,fullTarget)) (a₀ : A) (hf : ∀ a, (f a).val ∈ pairImage) :
    ∃ v : C(A,ambientDomain),
      (∀ a, ambientMap (v a)=(f a).val) ∧ (∀ a, v a ∈ pairDomain) := by
  obtain ⟨v,hv⟩ := exists_ambientMap_lift f a₀
  obtain ⟨w,hw,he⟩ := hf a₀
  obtain ⟨s,t,u,hs,ht,hu,heq⟩ := ambientMap_fibre_translation ((hv a₀).trans he.symm)
  let v' : C(A,ambientDomain) := ⟨fun a ↦ angleTranslate s t u (v a),
    (contMDiff_angleTranslate s t u).continuous.comp v.continuous⟩
  have hv' (a : A) : ambientMap (v' a)=(f a).val :=
    (ambientMap_angleTranslate s t u hs ht hu (v a)).trans (hv a)
  refine ⟨v',hv',ambientMap_lift_mem_pairDomain v' a₀ ?_ ?_⟩
  · change angleTranslate s t u (v a₀) ∈ pairDomain
    rwa [heq]
  · intro a
    rw [hv']
    exact hf a

end JainFirst.Pairwise.TrineAmbient

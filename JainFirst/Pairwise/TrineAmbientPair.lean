module

public import JainFirst.Pairwise.TrineAmbientNativeForm
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import all JainFirst.Pairwise.TrineAmbientBoundary

@[expose] public section

/-! An actual open neighbourhood on which the explicit sphere chart
straightens both native boundary constraints, including the trine converse. -/

noncomputable section
open Set Metric TauCeti
open scoped Manifold ContDiff RealInnerProductSpace

namespace JainFirst.Pairwise.TrineAmbient

theorem rotateVector_inner (q : ℝ) (u v : Vec3) :
    ⟪rotateVector q u, rotateVector q v⟫ = ⟪u,v⟫ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, rotateVector]
  linear_combination (u 0 * v 0 + u 1 * v 1) * (Real.sin_sq_add_cos_sq q)

theorem rotateVector_norm (q : ℝ) (v : Vec3) : ‖rotateVector q v‖ = ‖v‖ := by
  have h := rotateVector_inner q v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (rotateVector q v), norm_nonneg v]

theorem rotateVector_neg_left (q : ℝ) (v : Vec3) :
    rotateVector (-q) (rotateVector q v) = v := by
  ext i
  fin_cases i
  · simp [rotateVector]
    linear_combination (v 0) * (Real.sin_sq_add_cos_sq q)
  · simp [rotateVector]
    linear_combination (v 1) * (Real.sin_sq_add_cos_sq q)
  · rfl

/-- Undo the actual common longitude in the second sphere. -/
def secondRelative (z : ambientDomain) : Vec3 :=
  rotateVector (-z.val.1.1) ((ambientMap z).2.1 : Vec3)

theorem continuous_secondRelative : Continuous secondRelative := by
  have hc := contMDiff_ambientMap.continuous
  have hv : Continuous (fun z : ambientDomain ↦ ((ambientMap z).2.1 : Vec3)) :=
    continuous_subtype_val.comp hc.snd.fst
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [secondRelative, rotateVector] <;> fun_prop

/-- The native trine equation forces the total-height coordinate to vanish. -/
theorem ambientMap_trine_p_eq_zero (z : ambientDomain)
    (hz : trineMoment (ambientMap z)=0) : z.val.1.2=0 := by
  have h := congrArg (fun v : Vec3 ↦ v 2) ((trineMoment_eq_zero_iff _).mp hz)
  change (coordinates z).1.2 + ((coordinates z).2.1.2 + (coordinates z).2.2.2) = 0 at h
  rw [coordinates_apply] at h
  dsimp at h
  linarith

/-- Erase the three cotangent coordinates without changing the common angle
or the two normal momenta. Its image is on the flattened lower real plane. -/
def lowerPoint (z : ambientDomain) : ambientDomain :=
  ⟨((z.val.1.1,0),((z.val.2.1.1,0),(z.val.2.2.1,0))), by
    refine ⟨z.property.1, ?_, z.property.2.2.1, z.property.2.2.2⟩
    have h := (TrineAngles.domain_bounds z.property.1).2.2
    change (-z.val.2.1.1 + -z.val.2.2.1)^2 < 1 at h
    simp only [zero_add, mem_Ioo]
    constructor <;> nlinarith [sq_nonneg (z.val.2.1.1+z.val.2.2.1+1),
      sq_nonneg (z.val.2.1.1+z.val.2.2.1-1)]⟩

@[simp] theorem lowerPoint_coe (z : ambientDomain) :
    (lowerPoint z : Space) = ((z.val.1.1,0),((z.val.2.1.1,0),(z.val.2.2.1,0))) := rfl

theorem lowerPoint_trine (z : ambientDomain) : trineMoment (ambientMap (lowerPoint z))=0 :=
  ambientMap_real_boundary_trine _ rfl rfl rfl

theorem secondRelative_height (z : ambientDomain) :
    secondRelative z 2 = -z.val.2.1.1 := by
  change (coordinates z).2.1.2 = -z.val.2.1.1
  rw [coordinates_apply]

/-- Positive relative imaginary part selects exactly the existing radical branch. -/
theorem ambientMap_eq_lowerPoint (z : ambientDomain)
    (hz : trineMoment (ambientMap z)=0) (hy : 0 < secondRelative z 1) :
    ambientMap z = ambientMap (lowerPoint z) := by
  have hp := ambientMap_trine_p_eq_zero z hz
  let r := -z.val.2.1.1
  let s := -z.val.2.2.1
  let ell := Real.sqrt (1-(r+s)^2)
  let beta := Real.sqrt (chartDiscriminant r s)
  have hdisc : 0 < chartDiscriminant r s := z.property.1
  have hell : 0 < 1-(r+s)^2 := sub_pos.mpr (TrineAngles.domain_bounds z.property.1).2.2
  have hfirst : rotateVector (-z.val.1.1) ((ambientMap z).1 : Vec3) =
      firstPoint r s ell := by
    rw [first_lower_formula z hp, rotateVector_neg_left]
    rfl
  have hsum := (trineMoment_eq_zero_iff _).mp hz
  have hinner : ⟪((ambientMap z).1 : Vec3), ((ambientMap z).2.1 : Vec3)⟫ = -(1/2) := by
    apply inner_eq_of_unit_add_add_eq_zero
      (mem_sphere_zero_iff_norm.mp (ambientMap z).1.property)
      (mem_sphere_zero_iff_norm.mp (ambientMap z).2.1.property)
      (mem_sphere_zero_iff_norm.mp (ambientMap z).2.2.property)
    simpa only [add_assoc] using hsum
  have hdot : ell * secondRelative z 0 - (r+s)*r = -(1/2) := by
    rw [← rotateVector_inner (-z.val.1.1), hfirst] at hinner
    change ⟪firstPoint r s ell, secondRelative z⟫ = _ at hinner
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, firstPoint, secondRelative_height] at hinner
    dsimp [r] at hinner ⊢
    nlinarith [hinner]
  have hnorm : (secondRelative z 0)^2 + (secondRelative z 1)^2 + r^2 = 1 := by
    have hn : ‖secondRelative z‖ = 1 :=
      (rotateVector_norm _ _).trans
        (mem_sphere_zero_iff_norm.mp (ambientMap z).2.1.property)
    have hn2 := congrArg (fun x : ℝ ↦ x^2) hn
    rw [EuclideanSpace.real_norm_sq_eq] at hn2
    simpa only [Fin.sum_univ_three, secondRelative_height, one_pow, r] using hn2
  obtain ⟨hx,hy'⟩ := chart_positive_branch_unique r s ell beta
    (secondRelative z 0) (secondRelative z 1)
    (Real.sqrt_pos.mpr hell) (Real.sqrt_pos.mpr hdisc) hy
    (Real.sq_sqrt hell.le) (Real.sq_sqrt hdisc.le) hdot hnorm
  have hrelative : secondRelative z = secondPoint r s ell beta := by
    ext i
    fin_cases i
    · simpa [secondPoint] using hx
    · simpa [secondPoint] using hy'
    · exact secondRelative_height z
  have hrelative_lower : secondRelative (lowerPoint z) = secondPoint r s ell beta := by
    unfold secondRelative
    rw [second_lower_formula (lowerPoint z) rfl, rotateVector_neg_left]
    change TrineAngles.angularTrine r s 1 = secondPoint r s ell beta
    rw [TrineAngles.angularTrine_eq_native hdisc]
    rfl
  have h₁ : ((ambientMap z).1 : Vec3) = ((ambientMap (lowerPoint z)).1 : Vec3) := by
    rw [first_lower_formula z hp, first_lower_formula (lowerPoint z) rfl]
    rfl
  have h₂ : ((ambientMap z).2.1 : Vec3) = ((ambientMap (lowerPoint z)).2.1 : Vec3) := by
    have he := hrelative.trans hrelative_lower.symm
    have he' := congrArg (rotateVector z.val.1.1) he
    have hinv (v : Vec3) : rotateVector z.val.1.1 (rotateVector (-z.val.1.1) v) = v := by
      simpa only [neg_neg] using rotateVector_neg_left (-z.val.1.1) v
    change rotateVector z.val.1.1 (rotateVector (-z.val.1.1) ((ambientMap z).2.1 : Vec3)) =
      rotateVector z.val.1.1 (rotateVector (-z.val.1.1) ((ambientMap (lowerPoint z)).2.1 : Vec3)) at he'
    simpa only [hinv] using he'
  have hlower := (trineMoment_eq_zero_iff _).mp (lowerPoint_trine z)
  rw [h₁,h₂] at hsum
  have h₃ : ((ambientMap z).2.2 : Vec3) = ((ambientMap (lowerPoint z)).2.2 : Vec3) :=
    add_left_cancel (add_left_cancel (hsum.trans hlower.symm))
  exact Prod.ext (Subtype.ext h₁) (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃))

/-- A specified open neighbourhood of the whole clean circle selecting the
positive radical branch and the two short normal-angle intervals. -/
def pairDomain : TopologicalSpace.Opens ambientDomain :=
  ⟨{z | z.val.2.1.2 ∈ Ioo (-Real.pi/2) (Real.pi/2) ∧
    z.val.2.2.2 ∈ Ioo (-Real.pi/2) (Real.pi/2) ∧ 0 < secondRelative z 1}, by
    have hb : Continuous (fun z : ambientDomain ↦ z.val.2.1.2) := by fun_prop
    have hd : Continuous (fun z : ambientDomain ↦ z.val.2.2.2) := by fun_prop
    exact (isOpen_Ioo.preimage hb).inter
      ((isOpen_Ioo.preimage hd).inter (isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_secondRelative)))⟩

theorem axisPoint_mem_pairDomain (q : ℝ) : axisPoint q ∈ pairDomain := by
  change (0:ℝ) ∈ Ioo (-Real.pi/2) (Real.pi/2) ∧
    (0:ℝ) ∈ Ioo (-Real.pi/2) (Real.pi/2) ∧ 0 < secondRelative (axisPoint q) 1
  refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  have hr : secondRelative (axisPoint q) = TrineAngles.angularTrine 0 0 1 := by
    unfold secondRelative
    rw [second_lower_formula (axisPoint q) rfl, rotateVector_neg_left]
    simp only [axisPoint_coe, neg_zero]
  rw [hr, TrineAngles.angularTrine_eq_native (r := 0) (s := 0)
    (by norm_num [TrineAngles.discriminant])]
  norm_num [trineChart, secondPoint, chartDiscriminant]

/-- Both native boundary conditions are now characterized exactly on a
constructed open neighbourhood, not merely by one-way lower inclusion. -/
theorem ambientMap_trine_iff (z : ambientDomain) (hz : z ∈ pairDomain) :
    trineMoment (ambientMap z)=0 ↔
      z.val.1.2=0 ∧ z.val.2.1.2=0 ∧ z.val.2.2.2=0 := by
  constructor
  · intro hm
    have he := ambientMap_eq_lowerPoint z hm hz.2.2
    let lo := z.val.1.1-Real.pi/2
    let hi := z.val.1.1+Real.pi/2
    have hlen : hi-lo < 2*Real.pi := by dsimp [lo,hi]; linarith [Real.pi_pos]
    have hq : z.val.1.1 ∈ Ioo lo hi := by
      dsimp [lo,hi]; constructor <;> linarith [Real.pi_pos]
    have hz' : z ∈ branchSet lo hi := ⟨hq,hz.1,hz.2.1⟩
    have hw' : lowerPoint z ∈ branchSet lo hi :=
      ⟨hq, ⟨by change -Real.pi/2 < 0; linarith [Real.pi_pos],
             by change 0 < Real.pi/2; linarith [Real.pi_pos]⟩,
           ⟨by change -Real.pi/2 < 0; linarith [Real.pi_pos],
             by change 0 < Real.pi/2; linarith [Real.pi_pos]⟩⟩
    have hz0 := ambientMap_injOn_branchSet lo hi hlen hz' hw' he
    exact ⟨congrArg (fun w : ambientDomain ↦ w.val.1.2) hz0,
      congrArg (fun w : ambientDomain ↦ w.val.2.1.2) hz0,
      congrArg (fun w : ambientDomain ↦ w.val.2.2.2) hz0⟩
  · rintro ⟨hp,hb,hd⟩
    exact ambientMap_real_boundary_trine z hp hb hd

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The native positive chart restricted to the proved pair-normal-form neighbourhood. -/
def positivePairChart : PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  positiveChart.restrOpen pairDomain pairDomain.isOpen

/-- The negative arc chart uses the same actual pair-normal-form neighbourhood. -/
def negativePairChart : PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  negativeChart.restrOpen pairDomain pairDomain.isOpen

theorem axisPoint_mem_positivePairChart {q : ℝ} (hq : q ∈ Icc 0 Real.pi) :
    axisPoint q ∈ positivePairChart.source := by
  change axisPoint q ∈ (positiveChart.restrOpen pairDomain pairDomain.isOpen).source
  rw [PartialDiffeomorph.restrOpen_source]
  exact ⟨axisPoint_mem_positiveChart hq, axisPoint_mem_pairDomain q⟩

theorem axisPoint_mem_negativePairChart {q : ℝ} (hq : q ∈ Icc (-Real.pi) 0) :
    axisPoint q ∈ negativePairChart.source := by
  change axisPoint q ∈ (negativeChart.restrOpen pairDomain pairDomain.isOpen).source
  rw [PartialDiffeomorph.restrOpen_source]
  exact ⟨axisPoint_mem_negativeChart hq, axisPoint_mem_pairDomain q⟩

theorem otherAmbientMap_trine_iff (z : ambientDomain) (hz : z ∈ pairDomain) :
    trineMoment (otherAmbientMap z)=0 ↔
      z.val.1.2=0 ∧ z.val.2.1.2=0 ∧ z.val.2.2.2=0 := by
  change trineMoment (swapLast (ambientMap z))=0 ↔ _
  rw [swapLast_trineMoment, ambientMap_trine_iff z hz]

end JainFirst.Pairwise.TrineAmbient

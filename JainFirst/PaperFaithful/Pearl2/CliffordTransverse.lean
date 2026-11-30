module

public import JainFirst.PaperFaithful.Pearl2.CliffordIncidence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import all JainFirst.EquatorTorusDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# An actual hemisphere evaluation family with regular Clifford cell incidence

The two-marked family below consists of actual standard holomorphic discs, with
first mark one and second mark `-Circle.exp y`. Its actual two evaluations are
rotations of the two critical points of a coordinate removal. On an open set of
positive-cosine anchors, the actual input and output cell conditions are exactly
the vanishing of the displayed sine normal map. The derivative of that normal
map is a continuous linear equivalence. Thus regularity here concerns actual
disc evaluations and actual cell equations, rather than arbitrary linear data.

The carrier comparison between this explicit family and a native analytic
moduli chart remains separate. No native Fredholm or regularity theorem is
assumed or concluded by the finite-dimensional certificate.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.EquatorTorusDisc
open scoped ContDiff

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

private theorem circleExp_eq_one_iff_sin_zero {t : ℝ} (ht : 0 < Real.cos t) :
    Circle.exp t = 1 ↔ Real.sin t = 0 := by
  constructor
  · intro h
    have him := congrArg (fun z : Circle ↦ (z : ℂ).im) h
    simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Circle.coe_one,
      Complex.one_im] using him
  · intro h
    have hc : Real.cos t = 1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.mp h with hc | hc
      · exact hc
      · linarith
    apply Circle.ext
    apply Complex.ext <;> simp [Circle.coe_exp, hc, h]

private theorem circleExp_ne_neg_one {t : ℝ} (ht : 0 < Real.cos t) :
    Circle.exp t ≠ -(1 : Circle) := by
  intro h
  have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) h
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Circle.coe_neg,
    Circle.coe_one, Complex.neg_re, Complex.one_re] at hre
  linarith

private theorem circleRotation_eq {a : Circle} {t : ℝ} (ht : 0 < Real.cos t) :
    a * Circle.exp t = a ↔ Real.sin t = 0 := by
  have hc : a * Circle.exp t = a ↔ Circle.exp t = 1 := by
    simpa only [mul_one] using
      (mul_left_cancel_iff : a * Circle.exp t = a * 1 ↔ Circle.exp t = 1)
  exact hc.trans (circleExp_eq_one_iff_sin_zero ht)

private theorem circleRotation_ne_antipode (a : Circle) {t : ℝ}
    (ht : 0 < Real.cos t) : a * Circle.exp t ≠ -a := by
  intro h
  apply circleExp_ne_neg_one ht
  apply mul_left_cancel (a := a)
  simpa using h

/-- AD08, adaptation. Actual angular parameters for all torus coordinates and
the second boundary mark of one fixed hemisphere class. -/
abbrev CliffordRemovalParameters (n : ℕ) := (Fin n → ℝ) × ℝ

/-- AD08, adaptation. The active output angle has the orientation of the actual
hemisphere boundary; the outer hemisphere reverses the second marked angle. -/
def cliffordRemovalAngle (v : Fin n × Bool) (r : CliffordRemovalParameters n) : ℝ :=
  r.1 v.1 + (if v.2 then -1 else 1) * r.2

/-- AD08, adaptation. An open anchor domain around the actual removal incidence.
The anchors distinguish each critical pole from its opposite. -/
def CliffordRemovalDomain (v : Fin n × Bool) : Set (CliffordRemovalParameters n) :=
  {r | (∀ j, 0 < Real.cos (r.1 j)) ∧ 0 < Real.cos r.2 ∧
    0 < Real.cos (cliffordRemovalAngle v r)}

/-- AD08, adaptation. The actual removal parameters lie in an open anchor domain. -/
theorem isOpen_cliffordRemovalDomain (v : Fin n × Bool) :
    IsOpen (CliffordRemovalDomain v) := by
  apply IsOpen.inter
  · exact isOpen_iInter fun j ↦ isOpen_lt continuous_const (by fun_prop)
  · apply IsOpen.inter
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt continuous_const (by unfold cliffordRemovalAngle; fun_prop)

/-- AD08, adaptation. The critical removal point is in the actual anchor domain. -/
theorem zero_mem_cliffordRemovalDomain (v : Fin n × Bool) :
    0 ∈ CliffordRemovalDomain v := by
  simp [CliffordRemovalDomain, cliffordRemovalAngle]

/-- AD08, adaptation. The actual first marked value rotates the critical tuple
coordinate by coordinate. -/
def cliffordRemovalInput (maximum : Circle) (S : Finset (Fin n))
    (r : CliffordRemovalParameters n) : Fin n → Circle :=
  fun j ↦ cliffordCriticalPoint maximum (-maximum) S j * Circle.exp (r.1 j)

/-- CE04, construction-existence; AD08, adaptation. An actual two-marked
holomorphic hemisphere disc for every parameter in the open anchor domain. -/
def cliffordRemovalDisc (maximum : Circle) (v : Fin n × Bool)
    (S : Finset (Fin n)) (r : CliffordRemovalDomain v) : ProductTwiceMarkedDiscs v := by
  refine ⟨(standardThrough v (cliffordRemovalInput maximum S r.val),
    (1, -Circle.exp r.val.2)), relClass_standardThrough _ _, ?_⟩
  intro h
  apply circleExp_ne_neg_one r.property.2.1
  have hn := congrArg Neg.neg h
  simpa using hn.symm

/-- AD08, adaptation. The family evaluates to its actual chosen input rotation. -/
theorem cliffordRemovalDisc_input (maximum : Circle) (v : Fin n × Bool)
    (S : Finset (Fin n)) (r : CliffordRemovalDomain v) :
    (productTwiceMarkedEvaluation (cliffordRemovalDisc maximum v S r)).val.1 =
      cliffordRemovalInput maximum S r.val := by
  exact boundaryValue_standardThrough v _

/-- AD08, adaptation. The actual second evaluation is the corresponding rotated
output critical tuple, with the hemisphere orientation in its active coordinate. -/
theorem cliffordRemovalDisc_output (maximum : Circle) (v : Fin n × Bool)
    (S : Finset (Fin n)) (hi : v.1 ∈ S) (r : CliffordRemovalDomain v) (j : Fin n) :
    (productTwiceMarkedEvaluation (cliffordRemovalDisc maximum v S r)).val.2 j =
      cliffordCriticalPoint maximum (-maximum) (S.erase v.1) j *
        Circle.exp (if j = v.1 then cliffordRemovalAngle v r.val else r.val.1 j) := by
  change (standardThrough v (cliffordRemovalInput maximum S r.val)).boundaryValue
    (-Circle.exp r.val.2) j = _
  rw [boundaryValue_standardThrough_apply]
  by_cases hj : j = v.1
  · subst j
    cases hb : v.2 <;>
      simp [cliffordRemovalInput, cliffordCriticalPoint, hi, cliffordRemovalAngle, hb,
        Circle.exp_add, Circle.exp_neg, mul_assoc]
  · simp [hj, cliffordRemovalInput, cliffordCriticalPoint, Finset.mem_erase]

/-- AD08, adaptation. The explicit normal map for the actual cell incidence. -/
def cliffordRemovalNormal (v : Fin n × Bool) (r : CliffordRemovalParameters n) :
    CliffordRemovalParameters n :=
  ((fun j ↦ Real.sin (r.1 j)), Real.sin (cliffordRemovalAngle v r))

/-- AD08, adaptation. On the actual open anchor domain, the input and output
Morse cell incidence is exactly the zero set of the displayed normal map. -/
theorem cliffordRemovalDisc_cells_iff (maximum : Circle) (v : Fin n × Bool)
    (S : Finset (Fin n)) (hi : v.1 ∈ S) (r : CliffordRemovalDomain v) :
    (CliffordInputCell maximum S
      (productTwiceMarkedEvaluation (cliffordRemovalDisc maximum v S r)).val.1 ∧
    CliffordOutputCell (-maximum) (S.erase v.1)
      (productTwiceMarkedEvaluation (cliffordRemovalDisc maximum v S r)).val.2) ↔
      cliffordRemovalNormal v r.val = 0 := by
  classical
  rw [cliffordRemovalDisc_input]
  have hout (j : Fin n) := cliffordRemovalDisc_output maximum v S hi r j
  have hnormal : cliffordRemovalNormal v r.val = 0 ↔
      (∀ j, Real.sin (r.val.1 j) = 0) ∧
        Real.sin (cliffordRemovalAngle v r.val) = 0 := by
    simp only [cliffordRemovalNormal, Prod.mk_eq_zero, funext_iff, Pi.zero_apply]
  rw [hnormal]
  constructor
  · rintro ⟨hin, houtCell⟩
    have ha : Real.sin (cliffordRemovalAngle v r.val) = 0 := by
      have h := houtCell v.1
      simp only [Finset.not_mem_erase, ite_eq_right] at h
      rw [hout] at h
      have h' : -maximum * Circle.exp (cliffordRemovalAngle v r.val) = -maximum := by
        simpa [cliffordCriticalPoint] using h
      exact (circleRotation_eq (a := -maximum) r.property.2.2).mp h'
    refine ⟨fun j ↦ ?_, ha⟩
    by_cases hj : j ∈ S
    · have h := hin j
      have h' : maximum * Circle.exp (r.val.1 j) = maximum := by
        simpa [cliffordRemovalInput, cliffordCriticalPoint, hj] using h
      exact (circleRotation_eq (a := maximum) (r.property.1 j)).mp h'
    · have hji : j ≠ v.1 := fun h ↦ hj (h.symm ▸ hi)
      have h := houtCell j
      simp only [Finset.mem_erase, hj, and_false, ite_eq_right] at h
      rw [hout] at h
      have h' : -maximum * Circle.exp (r.val.1 j) = -maximum := by
        simpa [cliffordCriticalPoint, hji, hj] using h
      exact (circleRotation_eq (a := -maximum) (r.property.1 j)).mp h'
  · rintro ⟨hsin, ha⟩
    constructor
    · intro j
      by_cases hj : j ∈ S
      · simp only [CliffordInputCell, hj, ite_eq_left, cliffordRemovalInput,
          cliffordCriticalPoint]
        exact (circleRotation_eq (a := maximum) (r.property.1 j)).mpr (hsin j)
      · simp only [CliffordInputCell, hj, ite_eq_right, cliffordRemovalInput,
          cliffordCriticalPoint]
        simpa using circleRotation_ne_antipode (-maximum) (r.property.1 j)
    · intro j
      rw [hout]
      by_cases hj : j = v.1
      · subst j
        simp only [CliffordOutputCell, Finset.not_mem_erase, ite_eq_right,
          cliffordCriticalPoint, ite_eq_left]
        exact (circleRotation_eq (a := -maximum) r.property.2.2).mpr ha
      · by_cases hjS : j ∈ S
        · simp only [CliffordOutputCell, Finset.mem_erase, hj, not_false_eq_true, hjS,
            and_self, ite_eq_left, cliffordCriticalPoint, ite_eq_right]
          exact circleRotation_ne_antipode maximum (r.property.1 j)
        · simp only [CliffordOutputCell, Finset.mem_erase, hjS, and_false, ite_eq_right,
            cliffordCriticalPoint]
          exact (circleRotation_eq (a := -maximum) (r.property.1 j)).mpr (hsin j)

/-- AD08, adaptation. The derivative of the actual normal equations is an explicit
continuous linear equivalence, with its inverse retaining the orientation sign. -/
def cliffordRemovalNormalEquiv (v : Fin n × Bool) :
    CliffordRemovalParameters n ≃L[ℝ] CliffordRemovalParameters n where
  toFun r := (r.1, cliffordRemovalAngle v r)
  invFun r := (r.1, (if v.2 then -1 else 1) * (r.2 - r.1 v.1))
  map_add' r s := by
    ext <;> simp [cliffordRemovalAngle] <;> ring
  map_smul' c r := by
    ext <;> simp [cliffordRemovalAngle] <;> ring
  left_inv r := by
    cases v.2 <;> ext <;> simp [cliffordRemovalAngle] <;> ring
  right_inv r := by
    cases v.2 <;> ext <;> simp [cliffordRemovalAngle] <;> ring
  continuous_toFun := by unfold cliffordRemovalAngle; fun_prop
  continuous_invFun := by fun_prop

/-- AD08, adaptation. The actual cell normal map is strictly differentiable at
the removal point, with its explicit invertible derivative. -/
theorem cliffordRemovalNormal_hasStrictFDerivAt (v : Fin n × Bool) :
    HasStrictFDerivAt (cliffordRemovalNormal v)
      (cliffordRemovalNormalEquiv v).toContinuousLinearMap 0 := by
  let P : CliffordRemovalParameters n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.fst ℝ _ _
  let A : CliffordRemovalParameters n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj v.1).comp P +
      (if v.2 then -1 else 1) • ContinuousLinearMap.snd ℝ _ _
  have hx : HasStrictFDerivAt (fun r : CliffordRemovalParameters n ↦
      fun j ↦ Real.sin (r.1 j)) P 0 := by
    apply hasStrictFDerivAt_pi'.mpr
    intro j
    simpa using (((ContinuousLinearMap.proj j).comp P).hasStrictFDerivAt.sin)
  have ha : HasStrictFDerivAt (fun r : CliffordRemovalParameters n ↦
      Real.sin (cliffordRemovalAngle v r)) A 0 := by
    simpa [A, cliffordRemovalAngle] using A.hasStrictFDerivAt.sin
  convert hx.prodMk ha using 1
  ext r <;> rfl

/-- AD08, adaptation. The actual removal incidence has a surjective normal
derivative. Its full inverse is already given by `cliffordRemovalNormalEquiv`. -/
theorem cliffordRemovalNormal_fderiv_surjective (v : Fin n × Bool) :
    Surjective (fderiv ℝ (cliffordRemovalNormal v) 0) := by
  rw [(cliffordRemovalNormal_hasStrictFDerivAt v).hasFDerivAt.fderiv]
  exact (cliffordRemovalNormalEquiv v).surjective

end JainFirst.PaperFaithful.Pearl2

module

public import JainFirst.Pairwise.TrineAmbientComplex
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Descent
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import all JainFirst.Pairwise.TrineAmbientChart

/-! The full native trine map has angular-translation fibres. Its constant
model complex structure therefore satisfies the existing smooth-descent
criterion without an atlas-overlap construction. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "E₃" => EuclideanSpace ℝ (Fin 2) ×
  (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Translation in the three angle coordinates preserves the full source. -/
def angleTranslate (s t u : ℝ) (z : ambientDomain) : ambientDomain :=
  ⟨((z.val.1.1+s,z.val.1.2),
     ((z.val.2.1.1,z.val.2.1.2+t),(z.val.2.2.1,z.val.2.2.2+u))), z.property⟩

@[simp] theorem angleTranslate_coe (s t u : ℝ) (z : ambientDomain) :
    (angleTranslate s t u z : Space) =
      (z : Space)+((s,0),((0,t),(0,u))) := by
  ext <;> simp [angleTranslate]

theorem contMDiff_angleTranslate (s t u : ℝ) :
    ContMDiff IS IS ∞ (angleTranslate s t u) := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
  have hh := (contMDiff_subtype_val (I := IS) (U := ambientDomain) (n := ∞)).add
    (contMDiff_const (c := ((s,0),((0,t),(0,u)))))
  refine hh.congr ?_
  intro z
  exact angleTranslate_coe s t u z

theorem angleTranslate_derivative (s t u : ℝ) (z : ambientDomain)
    (v : TangentSpace IS z) : mfderiv IS IS (angleTranslate s t u) z v = v := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply]
  have he : (Subtype.val : ambientDomain → Space) ∘ angleTranslate s t u =
      (fun z : Space ↦ z+((s,0),((0,t),(0,u)))) ∘ Subtype.val :=
    funext (angleTranslate_coe s t u)
  rw [he, Manifold.mfderiv_comp_subtype_val_apply,
    ← mvfderiv_apply_eq_mfderiv_apply,TauCeti.mvfderiv_eq_fderiv_apply]
  have hd : HasFDerivAt (fun z : Space ↦ z+((s,0),((0,t),(0,u))))
      (ContinuousLinearMap.id ℝ Space) z.val :=
    (hasFDerivAt_id z.val).add_const ((s,0),((0,t),(0,u)))
  rw [hd.fderiv]
  rfl

/-- Any angular translation with trivial circle exponent leaves the actual
sphere-valued map unchanged. -/
theorem ambientMap_angleTranslate (s t u : ℝ)
    (hs : Circle.exp s=1) (ht : Circle.exp t=1) (hu : Circle.exp u=1)
    (z : ambientDomain) : ambientMap (angleTranslate s t u z)=ambientMap z := by
  apply Prod.ext
  · apply (anglePoint_eq_iff _ _).mpr
    constructor
    · rfl
    · simp [firstAngle, coordinates_apply, angleTranslate, Circle.exp_add, hs]
  · apply Prod.ext
    · apply (anglePoint_eq_iff _ _).mpr
      constructor
      · rfl
      · simp [secondAngle, coordinates_apply, angleTranslate, Circle.exp_add, hs, ht]
    · apply (anglePoint_eq_iff _ _).mpr
      constructor
      · rfl
      · simp [thirdAngle, coordinates_apply, angleTranslate, Circle.exp_add, hs, hu]

/-- Equality of native images recovers the three nonangular coordinates and
the three angular circle values; no branch interval is needed. -/
theorem ambientMap_fibre_coordinates {z w : ambientDomain}
    (h : ambientMap z=ambientMap w) :
    z.val.1.2=w.val.1.2 ∧ z.val.2.1.1=w.val.2.1.1 ∧ z.val.2.2.1=w.val.2.2.1 ∧
    Circle.exp z.val.1.1=Circle.exp w.val.1.1 ∧
    Circle.exp z.val.2.1.2=Circle.exp w.val.2.1.2 ∧
    Circle.exp z.val.2.2.2=Circle.exp w.val.2.2.2 := by
  have h₁ := (anglePoint_eq_iff (firstAngle z) (firstAngle w)).mp (congrArg Prod.fst h)
  have h₂ := (anglePoint_eq_iff (secondAngle z) (secondAngle w)).mp
    (congrArg (fun p : TrineProduct ↦ p.2.1) h)
  have h₃ := (anglePoint_eq_iff (thirdAngle z) (thirdAngle w)).mp
    (congrArg (fun p : TrineProduct ↦ p.2.2) h)
  simp only [firstAngle, secondAngle, thirdAngle, coordinates_apply] at h₁ h₂ h₃
  have ha : z.val.2.1.1=w.val.2.1.1 := neg_injective h₂.1
  have hc : z.val.2.2.1=w.val.2.2.1 := neg_injective h₃.1
  have hp : z.val.1.2=w.val.1.2 := by linarith [h₁.1]
  refine ⟨hp,ha,hc,h₁.2,?_,?_⟩
  · have hh := h₂.2
    simp only [ha,hc,Circle.exp_add,h₁.2] at hh
    exact mul_left_cancel (mul_right_cancel (mul_right_cancel hh))
  · have hh := h₃.2
    simp only [ha,hc,sub_eq_add_neg,Circle.exp_add,h₁.2] at hh
    exact mul_left_cancel (mul_right_cancel (mul_right_cancel hh))

/-- Each fibre is realised by an actual smooth translation whose native
derivative is the identity. -/
theorem ambientMap_fibre_translation {z w : ambientDomain}
    (h : ambientMap z=ambientMap w) :
    ∃ s t u : ℝ, Circle.exp s=1 ∧ Circle.exp t=1 ∧ Circle.exp u=1 ∧
      angleTranslate s t u z=w := by
  obtain ⟨hp,ha,hc,hq,hb,hd⟩ := ambientMap_fibre_coordinates h
  refine ⟨w.val.1.1-z.val.1.1,w.val.2.1.2-z.val.2.1.2,
    w.val.2.2.2-z.val.2.2.2,?_,?_,?_,?_⟩
  · simp [Circle.exp_sub,hq]
  · simp [Circle.exp_sub,hb]
  · simp [Circle.exp_sub,hd]
  · apply Subtype.ext
    ext <;> simp [angleTranslate,hp,ha,hc]

/-- The native constant structure on the full angular cover. -/
def fullSourceJ : SmoothAlmostComplexStructure IS ambientDomain :=
  ((fullLinearJ.constSmooth.toContMDiff ⊤).restrictOpen ambientDomain).toSmooth

@[simp] theorem fullSourceJ_apply (z : ambientDomain) (v : TangentSpace IS z) :
    fullSourceJ z v=fullLinearJ v := by
  simp only [fullSourceJ, ContMDiffAlmostComplexStructure.toSmooth_apply,
    ContMDiffAlmostComplexStructure.restrictOpen_apply,
    Manifold.tangentSpaceOpenEquiv_apply, Manifold.tangentSpaceOpenEquiv_symm_apply,
    SmoothAlmostComplexStructure.toContMDiff_apply, AlmostComplexStructure.constSmooth_apply]

-- Give both vector equalities the common model space explicitly. Otherwise the kernel
-- may compare the two base points before unfolding TangentSpace during export replay.
/-- The actual native map satisfies the tangent compatibility required by
Tau Ceti's smooth almost-complex descent theorem. -/
theorem fullSourceJ_respects_fibres {z w : ambientDomain}
    (v : TangentSpace IS z) (v' : TangentSpace IS w)
    (h : ambientMap z=ambientMap w)
    (hv : @Eq E₃ (mfderiv IS I₃ ambientMap z v) (mfderiv IS I₃ ambientMap w v')) :
    @Eq E₃ (mfderiv IS I₃ ambientMap z (fullSourceJ z v))
      (mfderiv IS I₃ ambientMap w (fullSourceJ w v')) := by
  obtain ⟨s,t,u,hs,ht,hu,he⟩ := ambientMap_fibre_translation h
  apply SmoothAlmostComplexStructure.mfderiv_apply_eq_of_deck fullSourceJ
    (ambientMap_derivative_injective w) he
    ((contMDiff_angleTranslate s t u).mdifferentiableAt (by simp))
    (funext (ambientMap_angleTranslate s t u hs ht hu))
    (fun a ↦ ?_) v v' hv
  simp only [angleTranslate_derivative,fullSourceJ_apply]

end JainFirst.Pairwise.TrineAmbient

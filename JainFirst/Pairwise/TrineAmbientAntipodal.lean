module

public import JainFirst.Pairwise.TrineGlobalTransport

/-! The simultaneous sphere antipode in the explicit trine coordinates,
including its actual manifold derivative. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

local instance : Fact (Module.finrank ℝ Vec3 = 2+1) := ⟨finrank_euclideanSpace_fin⟩

/-- Simultaneous antipodal action on the three actual sphere factors. -/
def ambientAntipode (p : TrineProduct) : TrineProduct := (-p.1,(-p.2.1,-p.2.2))

@[simp] theorem ambientAntipode_twice (p : TrineProduct) :
    ambientAntipode (ambientAntipode p)=p := by simp [ambientAntipode]

theorem contMDiff_ambientAntipode : ContMDiff I₃ I₃ ∞ ambientAntipode :=
  (contMDiff_neg_sphere.comp contMDiff_fst).prodMk
    ((contMDiff_neg_sphere.comp (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_neg_sphere.comp (contMDiff_snd.comp contMDiff_snd)))

/-- The derivative of the lifted antipode in the six real coordinates. -/
def antipodalLinear : Space →L[ℝ] Space :=
  (qL.prod (-pL)).prod (((-aL).prod bL).prod ((-cL).prod dL))

@[simp] theorem antipodalLinear_apply (v : Space) :
    antipodalLinear v=((v.1.1,-v.1.2),((-v.2.1.1,v.2.1.2),(-v.2.2.1,v.2.2.2))) := rfl

/-- One lifted half-turn; its square is a full angular deck translation. -/
def antipodalLift (z : ambientDomain) : ambientDomain :=
  ⟨antipodalLinear z + ((Real.pi,0),((0,0),(0,0))),by
    rcases z.property with ⟨hd,h₁,h₂,h₃⟩
    change 0<TrineAngles.discriminant (-z.val.2.1.1) (-z.val.2.2.1) at hd
    simp only [ambientDomain,Opens.mem_mk,mem_ofPred_eq,momenta_apply,
      antipodalLinear_apply,Prod.fst_add,Prod.snd_add,add_zero,neg_neg,TrineAngles.domain]
    change 0<TrineAngles.discriminant z.val.2.1.1 z.val.2.2.1 ∧
      -z.val.1.2 + -z.val.2.1.1 + -z.val.2.2.1 ∈ Ioo (-1:ℝ) 1 ∧
      z.val.2.1.1 ∈ Ioo (-1:ℝ) 1 ∧ z.val.2.2.1 ∈ Ioo (-1:ℝ) 1
    have he : TrineAngles.discriminant (-z.val.2.1.1) (-z.val.2.2.1)=
        TrineAngles.discriminant z.val.2.1.1 z.val.2.2.1 := by
      dsimp [TrineAngles.discriminant]; ring
    rw [he] at hd
    rcases h₁ with ⟨h₁l,h₁r⟩
    rcases h₂ with ⟨h₂l,h₂r⟩
    rcases h₃ with ⟨h₃l,h₃r⟩
    refine ⟨hd,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith⟩

@[simp] theorem antipodalLift_coe (z : ambientDomain) :
    (antipodalLift z : Space)=antipodalLinear z + ((Real.pi,0),((0,0),(0,0))) := rfl

theorem contMDiff_antipodalLift : ContMDiff IS IS ∞ antipodalLift := by
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
  exact ((antipodalLinear.contDiff.add contDiff_const).contMDiff.comp contMDiff_subtype_val)

theorem antipodalLift_derivative (z : ambientDomain) (v : TangentSpace IS z) :
    mfderiv IS IS antipodalLift z v=antipodalLinear v := by
  rw [← Manifold.mfderiv_subtype_val_comp_apply]
  change mfderiv IS IS ((fun w : Space ↦ antipodalLinear w +
    ((Real.pi,0),((0,0),(0,0)))) ∘ Subtype.val) z v=_
  rw [Manifold.mfderiv_comp_subtype_val_apply,mfderiv_eq_fderiv]
  exact congrArg (fun L : Space →L[ℝ] Space ↦ L v)
    (antipodalLinear.hasFDerivAt.add_const _).fderiv

theorem antipodalLinear_fullLinearJ (v : Space) :
    fullLinearJ (antipodalLinear v)= -antipodalLinear (fullLinearJ v) := by
  ext <;> simp [fullLinearJ_apply,antipodalLinear_apply]

private theorem anglePoint_antipodal (z w : SphereCylinder.angleDomain)
    (hθ : w.val.1=z.val.1+Real.pi) (hh : w.val.2= -z.val.2) :
    SphereCylinder.nativeAnglePoint w= -SphereCylinder.nativeAnglePoint z := by
  apply Subtype.ext
  change SphereCylinder.angleVector w= -SphereCylinder.angleVector z
  ext i
  fin_cases i <;>
    simp [SphereCylinder.angleVector,hθ,hh,SphereCylinder.radius_neg]

/-- The lifted formula is exactly simultaneous negation on the actual spheres. -/
theorem ambientMap_antipodalLift (z : ambientDomain) :
    ambientMap (antipodalLift z)=ambientAntipode (ambientMap z) := by
  apply Prod.ext
  · apply anglePoint_antipodal
    · simp [firstAngle,coordinates_apply,antipodalLift,antipodalLinear_apply]
    · simp [firstAngle,coordinates_apply,antipodalLift,antipodalLinear_apply]; ring
  · apply Prod.ext
    · apply anglePoint_antipodal
      · simp [secondAngle,coordinates_apply,antipodalLift,antipodalLinear_apply,
          TrineAngles.X_even]
        ring
      · simp [secondAngle,coordinates_apply,antipodalLift,antipodalLinear_apply]
    · apply anglePoint_antipodal
      · simp [thirdAngle,coordinates_apply,antipodalLift,antipodalLinear_apply,
          TrineAngles.Y_even]
        ring
      · simp [thirdAngle,coordinates_apply,antipodalLift,antipodalLinear_apply]

theorem circleMap_antipodalLift (other : Bool) (z : ambientDomain) :
    circleMap other (antipodalLift z)=ambientAntipode (circleMap other z) := by
  cases other
  · exact ambientMap_antipodalLift z
  · exact congrArg swapLast (ambientMap_antipodalLift z)

/-- Derivative-level equivariance of the actual sphere chart. -/
theorem circleMap_antipodal_derivative (other : Bool) (z : ambientDomain)
    (v : TangentSpace IS z) :
    mfderiv I₃ I₃ ambientAntipode (circleMap other z)
      (mfderiv IS I₃ (circleMap other) z v)=
        mfderiv IS I₃ (circleMap other) (antipodalLift z) (antipodalLinear v) := by
  have he : ambientAntipode ∘ circleMap other=circleMap other ∘ antipodalLift :=
    funext (fun z ↦ (circleMap_antipodalLift other z).symm)
  have hd := congrArg (fun f : ambientDomain → TrineProduct ↦ mfderiv IS I₃ f z v) he
  rw [mfderiv_comp_apply z (contMDiff_ambientAntipode.mdifferentiableAt (by simp))
    ((contMDiff_circleMap other).mdifferentiableAt (by simp)),
    mfderiv_comp_apply z ((contMDiff_circleMap other).mdifferentiableAt (by simp))
      (contMDiff_antipodalLift.mdifferentiableAt (by simp)),antipodalLift_derivative] at hd
  exact hd

end JainFirst.Pairwise.TrineAmbient

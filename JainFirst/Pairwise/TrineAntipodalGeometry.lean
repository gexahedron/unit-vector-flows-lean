module

public import JainFirst.Native.SphereAntipodalGeometry
public import JainFirst.Pairwise.TrineGlobalStrips
import all JainFirst.Pairwise.TrineAmbientOtherCircle

/-! The simultaneous sphere antipode is an anti-symplectic diffeomorphism
preserving both actual boundary constraints. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual simultaneous antipode as a smooth involutive diffeomorphism. -/
def ambientAntipodeDiffeomorph : TrineProduct ≃ₘ⟮I₃, I₃⟯ TrineProduct where
  toFun := ambientAntipode
  invFun := ambientAntipode
  left_inv := ambientAntipode_twice
  right_inv := ambientAntipode_twice
  contMDiff_toFun := contMDiff_ambientAntipode
  contMDiff_invFun := contMDiff_ambientAntipode

@[simp] theorem ambientAntipodeDiffeomorph_apply (p : TrineProduct) :
    ambientAntipodeDiffeomorph p = ambientAntipode p := rfl

/-- The differential acts by the three sphere-antipode differentials. -/
theorem ambientAntipode_mfderiv (p : TrineProduct) (v : TangentSpace I₃ p) :
    mfderiv I₃ I₃ ambientAntipode p v =
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.1 v.1,
        mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.2.1 v.2.1,
        mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.2.2 v.2.2) := by
  change mfderiv I₃ I₃
    (Prod.map sphereAntipode (Prod.map sphereAntipode sphereAntipode)) p v = _
  rw [mfderiv_prodMap (sphereAntipode.mdifferentiable (by simp) _)
    ((sphereAntipode.mdifferentiable (by simp) _).prodMap
      (sphereAntipode.mdifferentiable (by simp) _)),
    mfderiv_prodMap (sphereAntipode.mdifferentiable (by simp) _)
      (sphereAntipode.mdifferentiable (by simp) _)]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneous antipodes reverse the actual product symplectic form. -/
theorem ambientAntipode_antiForm (p : TrineProduct) (v w : TangentSpace I₃ p) :
    (show ℝ from trineProductForm.eval₂ (ambientAntipode p) (mfderiv I₃ I₃ ambientAntipode p v)
      (mfderiv I₃ I₃ ambientAntipode p w)) = -(show ℝ from trineProductForm.eval₂ p v w) := by
  rw [triple_area_components, triple_area_components,
    ambientAntipode_mfderiv, ambientAntipode_mfderiv]
  change sphereAreaForm.eval₂ (sphereAntipode p.1)
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.1 v.1)
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.1 w.1) +
    (sphereAreaForm.eval₂ (sphereAntipode p.2.1)
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.2.1 v.2.1)
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.2.1 w.2.1) +
    sphereAreaForm.eval₂ (sphereAntipode p.2.2)
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.2.2 v.2.2)
      (mfderiv (𝓡 2) (𝓡 2) sphereAntipode p.2.2 w.2.2)) = _
  rw [sphereAntipode_antiForm, sphereAntipode_antiForm, sphereAntipode_antiForm]
  simp only [neg_add]

/-- The trine zero level is invariant. -/
theorem ambientAntipode_globalTrine : MapsTo ambientAntipode globalTrine globalTrine := by
  intro p hp
  change trineMomentCoordinates (ambientAntipode p) = 0
  rw [trineMomentCoordinates_eq_zero_iff, trineMoment_eq_zero_iff]
  have h := (trineMoment_eq_zero_iff p).mp
    ((trineMomentCoordinates_eq_zero_iff p).mp hp)
  change -(p.1 : Vec3) + (-(p.2.1 : Vec3) + -(p.2.2 : Vec3)) = 0
  rw [← neg_add, ← neg_add, h, neg_zero]

/-- The product equator torus is invariant. -/
theorem ambientAntipode_globalEquators : MapsTo ambientAntipode globalEquators globalEquators := by
  rintro p ⟨h₁, h₂, h₃⟩
  change (-(p.1 : Vec3)) 2 = 0 ∧ (-(p.2.1 : Vec3)) 2 = 0 ∧ (-(p.2.2 : Vec3)) 2 = 0
  simp only [PiLp.neg_apply, h₁, h₂, h₃, neg_zero, and_self]

end JainFirst.Pairwise.TrineAmbient

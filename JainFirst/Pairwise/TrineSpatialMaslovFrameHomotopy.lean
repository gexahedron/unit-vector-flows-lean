module

public import JainFirst.Pairwise.TrineSpatialMaslovPlaneFrames
public import JainFirst.Native.StripAnalysis.StripComplexFrameWinding

/-!
# Boundary determinant winding under actual symplectic frame homotopies

During the change from the frozen variable structure to the round structure,
the same real boundary columns are read in compatible complex coordinates.
The resulting four signed determinant phases form a homotopy of closed
circle loops. Closure follows from equal physical readouts at the common
end faces and equal end planes, not from an index equality assumption.
-/

public noncomputable section

open Complex Function Set TauCeti
open scoped unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "E" n:max => H n ≃L[ℂ] H n
local notation "Sqr" => I × I
local notation "edge" b:max => (ite (b = true) (1 : I) 0)

/-- The actual phase is insensitive to the basis of each of the four real
planes, throughout a compatible structure change. -/
theorem trineMaslovRelativePhase_congr_planes {n : ℕ}
    (A B A' B' : Bool → I → E n) (t : I)
    (hA : ∀ b, trineMaslovFramePlane (A b t) = trineMaslovFramePlane (A' b t))
    (hB : ∀ b, trineMaslovFramePlane (B b t) = trineMaslovFramePlane (B' b t)) :
    relativeComplexFramePhase A B t = relativeComplexFramePhase A' B' t := by
  have h₀ (b : Bool) := complexFrameSquaredPhase_eq_of_plane
    (isMaximalTotallyReal_realSubspace (n := Fin n)) (A b t) (A' b t) (hA b)
  have h₁ (b : Bool) := complexFrameSquaredPhase_eq_of_plane
    (isMaximalTotallyReal_realSubspace (n := Fin n)) (B b t) (B' b t) (hB b)
  simp only [relativeComplexFramePhase, h₀, h₁]

/-- Two continuous symplectic homotopies, based at the identity and agreeing
at the common end faces, transport the actual boundary frames without
changing the integer degree of their relative loop. -/
theorem exists_trineMaslov_transportedFrameDegree {n : ℕ}
    (form : SymplecticForm (H n)) (hform : ∀ v w, (inner ℂ v w).im = form v w)
    (S T : I × Sqr → H n ≃L[ℝ] H n)
    (hS : Continuous fun z ↦ (S z : H n →L[ℝ] H n))
    (hT : Continuous fun z ↦ (T z : H n →L[ℝ] H n))
    (hSω : ∀ z v w, form (S z v) (S z w) = form v w)
    (hTω : ∀ z v w, form (T z v) (T z w) = form v w)
    (hS0 : ∀ q, S (0, q) = ContinuousLinearEquiv.refl ℝ (H n))
    (hT0 : ∀ q, T (0, q) = ContinuousLinearEquiv.refl ℝ (H n))
    (hEnds : ∀ (d : Bool) (z : I) (t : I), S (z, (edge d, t)) = T (z, (edge d, t)))
    (A B : Bool → I → E n)
    (hA : ∀ b, Continuous fun t ↦ (A b t : H n →L[ℂ] H n))
    (hB : ∀ b, Continuous fun t ↦ (B b t : H n →L[ℂ] H n))
    (hAI : ∀ b t v, v ∈ trineMaslovFramePlane (A b t) →
      ∀ w ∈ trineMaslovFramePlane (A b t), form v w = 0)
    (hBI : ∀ b t v, v ∈ trineMaslovFramePlane (B b t) →
      ∀ w ∈ trineMaslovFramePlane (B b t), form v w = 0)
    (hAB : ∀ (d b : Bool), trineMaslovFramePlane (A b (edge d)) = trineMaslovFramePlane (B b (edge d)))
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ t, Γ t = relativeComplexFramePhase A B t) :
    ∃ (A' B' : Bool → I → E n) (Γ' : Path (1 : Circle) 1),
      (∀ b t, trineMaslovFramePlane (A' b t) =
        (trineMaslovFramePlane (A b t)).map (S (1, (t, edge b))).toLinearMap) ∧
      (∀ b t, trineMaslovFramePlane (B' b t) =
        (trineMaslovFramePlane (B b t)).map (T (1, (t, edge b))).toLinearMap) ∧
      (∀ t, Γ' t = relativeComplexFramePhase A' B' t) ∧ Circle.degree Γ = Circle.degree Γ' := by
  let q (b : Bool) (z : I × I) : I × Sqr := (z.1, (z.2, edge b))
  have hq (b : Bool) : Continuous (q b) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  let FS (b : Bool) (z : I × I) := trineMaslovTransportFrame (S (q b z)) (A b z.2)
    (trineMaslovTransportMatrix_det_ne_zero form hform _ _ (hSω _) (hAI b z.2))
  let FT (b : Bool) (z : I × I) := trineMaslovTransportFrame (T (q b z)) (B b z.2)
    (trineMaslovTransportMatrix_det_ne_zero form hform _ _ (hTω _) (hBI b z.2))
  have hFS (b : Bool) : Continuous fun z ↦ (FS b z : H n →L[ℂ] H n) :=
    continuous_trineMaslovTransportFrame _ _ (hS.comp (hq b)) ((hA b).comp continuous_snd) _
  have hFT (b : Bool) : Continuous fun z ↦ (FT b z : H n →L[ℂ] H n) :=
    continuous_trineMaslovTransportFrame _ _ (hT.comp (hq b)) ((hB b).comp continuous_snd) _
  have hFSP (b : Bool) (z : I × I) : trineMaslovFramePlane (FS b z) =
      (trineMaslovFramePlane (A b z.2)).map (S (q b z)).toLinearMap :=
    trineMaslovTransportFrame_plane _ _ _
  have hFTP (b : Bool) (z : I × I) : trineMaslovFramePlane (FT b z) =
      (trineMaslovFramePlane (B b z.2)).map (T (q b z)).toLinearMap :=
    trineMaslovTransportFrame_plane _ _ _
  let p (z : I × I) := relativeComplexFramePhase (fun b t ↦ FS b (z.1, t))
    (fun b t ↦ FT b (z.1, t)) z.2
  have hp : Continuous p := by
    change Continuous (fun z : I × I ↦ complexFrameSquaredPhase (FS false z) *
      (complexFrameSquaredPhase (FS true z))⁻¹ * (complexFrameSquaredPhase (FT false z))⁻¹ *
      complexFrameSquaredPhase (FT true z))
    exact ((((hFS false).normalizedDet.pow 2).mul ((hFS true).normalizedDet.pow 2).inv).mul
      ((hFT false).normalizedDet.pow 2).inv).mul ((hFT true).normalizedDet.pow 2)
  have hpEnd (τ : I) (d : Bool) : p (τ, edge d) = 1 := by
    apply relativeComplexFramePhase_eq_one (isMaximalTotallyReal_realSubspace (n := Fin n))
    intro b
    change trineMaslovFramePlane (FS b (τ, edge d)) = trineMaslovFramePlane (FT b (τ, edge d))
    rw [hFSP, hFTP, hAB, show q b (τ, edge d) = (τ, (edge d, edge b)) from rfl, hEnds]
  let Γ' : Path (1 : Circle) 1 := ⟨⟨fun t ↦ p (1, t), hp.comp (continuous_const.prodMk continuous_id)⟩,
    hpEnd 1 false, hpEnd 1 true⟩
  have hpZero (t : I) : p (0, t) = Γ t := by
    rw [hΓ]
    apply trineMaslovRelativePhase_congr_planes
    · intro b
      rw [hFSP, show q b (0, t) = (0, (t, edge b)) from rfl, hS0]
      exact Submodule.map_id _
    · intro b
      rw [hFTP, show q b (0, t) = (0, (t, edge b)) from rfl, hT0]
      exact Submodule.map_id _
  refine ⟨fun b t ↦ FS b (1, t), fun b t ↦ FT b (1, t), Γ',
    (fun b t ↦ hFSP b (1, t)), (fun b t ↦ hFTP b (1, t)), fun _ ↦ rfl, ?_⟩
  exact Circle.degree_eq_of_homotopy Γ Γ' ⟨p, hp⟩ hpZero (fun _ ↦ rfl)
    (fun τ ↦ (hpEnd τ false).trans (hpEnd τ true).symm)

end JainFirst.Pairwise.TrineAmbient

module

public import JainFirst.Pairwise.TrineSpatialCappedPhaseClass
public import JainFirst.Pairwise.TrineSpatialMaslovFrameHomotopy

/-!
# The actual endpoint prisms of the round-frame change

The real columns of a boundary frame are transported by the constructed
symplectic gauge.  Their complex extensions define a continuous square of
determinant phases.  The change of horizontal angle is exactly the difference
of its two end-prism angles.  At matched physical ends the prism phases agree,
independently of the chosen real bases.
-/

@[expose] public noncomputable section

open Complex Function Set TauCeti
open scoped unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Native.StripAnalysis TrineThomChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "E" n:max => H n ≃L[ℂ] H n
local notation "Sqr" => I × I
local notation "edge" b:max => (if b then (1 : I) else 0)

/-- The phase of the lower determinant divided by the upper determinant,
with the orientation of the native compactified square. -/
def trineBoundaryFramePhase {n : ℕ} (A : Bool → I → E n)
    (hA : ∀ b, Continuous fun t ↦ (A b t : H n →L[ℂ] H n)) : C(I, Circle) :=
  ⟨fun t ↦ complexFrameSquaredPhase (A false t) * (complexFrameSquaredPhase (A true t))⁻¹,
    ((hA false).normalizedDet.pow 2).mul ((hA true).normalizedDet.pow 2).inv⟩

/-- The signed horizontal angle of the two actual complex frames. -/
def trineBoundaryFrameAngle {n : ℕ} (A : Bool → I → E n)
    (hA : ∀ b, Continuous fun t ↦ (A b t : H n →L[ℂ] H n)) : ℝ :=
  circlePathAngle (trineBoundaryFramePhase A hA)

theorem trineBoundaryFrameAngle_eq_sub {n : ℕ} (A : Bool → I → E n)
    (hA : ∀ b, Continuous fun t ↦ (A b t : H n →L[ℂ] H n)) :
    trineBoundaryFrameAngle A hA =
      circlePathAngle ⟨fun t ↦ complexFrameSquaredPhase (A false t), (hA false).normalizedDet.pow 2⟩ -
        circlePathAngle ⟨fun t ↦ complexFrameSquaredPhase (A true t), (hA true).normalizedDet.pow 2⟩ := by
  change circlePathAngle
    ((⟨fun t ↦ complexFrameSquaredPhase (A false t), (hA false).normalizedDet.pow 2⟩ : C(I, Circle)) *
      (⟨fun t ↦ complexFrameSquaredPhase (A true t), (hA true).normalizedDet.pow 2⟩ : C(I, Circle))⁻¹) = _
  rw [circlePathAngle_mul, circlePathAngle_inv, sub_eq_add_neg]

variable {n : ℕ} (form : SymplecticForm (H n))
  (hform : ∀ v w, (inner ℂ v w).im = form v w)
  (S : I × Sqr → H n ≃L[ℝ] H n)
  (hS : Continuous fun z ↦ (S z : H n →L[ℝ] H n))
  (hSω : ∀ z v w, form (S z v) (S z w) = form v w)
  (A : Bool → I → E n)
  (hA : ∀ b, Continuous fun t ↦ (A b t : H n →L[ℂ] H n))
  (hAI : ∀ b t v, v ∈ trineMaslovFramePlane (A b t) →
    ∀ w ∈ trineMaslovFramePlane (A b t), form v w = 0)

/-- The complex extension of the literal symplectically transported real
boundary columns, at every homotopy parameter. -/
def trineRoundPhaseFrame (b : Bool) (z : I × I) : E n :=
  trineMaslovTransportFrame (S (z.1, (z.2, edge b))) (A b z.2)
    (trineMaslovTransportMatrix_det_ne_zero form hform _ _ (hSω _) (hAI b z.2))

include hS hA in
theorem trineRoundPhaseFrame_continuous (b : Bool) :
    Continuous fun z ↦ (trineRoundPhaseFrame form hform S hSω A hAI b z : H n →L[ℂ] H n) :=
  continuous_trineMaslovTransportFrame _ _
    (hS.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
    ((hA b).comp continuous_snd) _

theorem trineRoundPhaseFrame_plane (b : Bool) (z : I × I) :
    trineMaslovFramePlane (trineRoundPhaseFrame form hform S hSω A hAI b z) =
      (trineMaslovFramePlane (A b z.2)).map (S (z.1, (z.2, edge b))).toLinearMap :=
  trineMaslovTransportFrame_plane _ _ _

/-- The actual square of determinant phases during the compatible change
of complex coordinates. -/
def trineRoundPhasePrism : C(I × I, Circle) :=
  ⟨fun z ↦ complexFrameSquaredPhase (trineRoundPhaseFrame form hform S hSω A hAI false z) *
      (complexFrameSquaredPhase (trineRoundPhaseFrame form hform S hSω A hAI true z))⁻¹,
    ((trineRoundPhaseFrame_continuous form hform S hS hSω A hA hAI false).normalizedDet.pow 2).mul
      ((trineRoundPhaseFrame_continuous form hform S hS hSω A hA hAI true).normalizedDet.pow 2).inv⟩

theorem trineRoundPhasePrism_zero
    (hS0 : ∀ q, S (0, q) = ContinuousLinearEquiv.refl ℝ (H n)) (t : I) :
    trineRoundPhasePrism form hform S hS hSω A hA hAI (0, t) =
      trineBoundaryFramePhase A hA t := by
  have he (b : Bool) :
      complexFrameSquaredPhase (trineRoundPhaseFrame form hform S hSω A hAI b (0, t)) =
        complexFrameSquaredPhase (A b t) := by
    apply complexFrameSquaredPhase_eq_of_plane (isMaximalTotallyReal_realSubspace (n := Fin n))
    change trineMaslovFramePlane (trineRoundPhaseFrame form hform S hSω A hAI b (0, t)) =
      trineMaslovFramePlane (A b t)
    rw [trineRoundPhaseFrame_plane, hS0]
    exact Submodule.map_id _
  simp only [trineRoundPhasePrism, trineBoundaryFramePhase, ContinuousMap.coe_mk, he]

/-- The round boundary angle differs from the original angle by the
explicit two chord-prism angles, with no unspecified integer correction. -/
theorem trineRoundPhasePrism_angle
    (hS0 : ∀ q, S (0, q) = ContinuousLinearEquiv.refl ℝ (H n)) :
    trineBoundaryFrameAngle (fun b t ↦ trineRoundPhaseFrame form hform S hSω A hAI b (1, t))
        (fun b ↦ (trineRoundPhaseFrame_continuous form hform S hS hSω A hA hAI b).comp
          (continuous_const.prodMk continuous_id)) - trineBoundaryFrameAngle A hA =
      circlePathAngle ((trineRoundPhasePrism form hform S hS hSω A hA hAI).comp
        ⟨fun t ↦ (t, 1), continuous_id.prodMk continuous_const⟩) -
      circlePathAngle ((trineRoundPhasePrism form hform S hS hSω A hA hAI).comp
        ⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩) := by
  have h := circleSquare_prism_balance (trineRoundPhasePrism form hform S hS hSω A hA hAI)
  have hz : (trineRoundPhasePrism form hform S hS hSω A hA hAI).comp
      ⟨fun t ↦ (0, t), continuous_const.prodMk continuous_id⟩ = trineBoundaryFramePhase A hA :=
    ContinuousMap.ext (trineRoundPhasePrism_zero form hform S hS hSω A hA hAI hS0)
  rw [hz] at h
  exact h

/-- End-prism phases agree whenever the actual symplectic gauges and the
actual boundary planes agree at the paired chord faces. No equality of the
chosen bases is required. -/
theorem trineRoundPhasePrism_eq_at_ends
    (T : I × Sqr → H n ≃L[ℝ] H n)
    (hT : Continuous fun z ↦ (T z : H n →L[ℝ] H n))
    (hTω : ∀ z v w, form (T z v) (T z w) = form v w)
    (B : Bool → I → E n)
    (hB : ∀ b, Continuous fun t ↦ (B b t : H n →L[ℂ] H n))
    (hBI : ∀ b t v, v ∈ trineMaslovFramePlane (B b t) →
      ∀ w ∈ trineMaslovFramePlane (B b t), form v w = 0)
    (d e : Bool)
    (hGauge : ∀ τ t, S (τ, (edge d, t)) = T (τ, (edge e, t)))
    (hPlane : ∀ b, trineMaslovFramePlane (A b (edge d)) = trineMaslovFramePlane (B b (edge e)))
    (τ : I) :
    trineRoundPhasePrism form hform S hS hSω A hA hAI (τ, edge d) =
      trineRoundPhasePrism form hform T hT hTω B hB hBI (τ, edge e) := by
  have he (b : Bool) :
      complexFrameSquaredPhase (trineRoundPhaseFrame form hform S hSω A hAI b (τ, edge d)) =
        complexFrameSquaredPhase (trineRoundPhaseFrame form hform T hTω B hBI b (τ, edge e)) := by
    apply complexFrameSquaredPhase_eq_of_plane (isMaximalTotallyReal_realSubspace (n := Fin n))
    change trineMaslovFramePlane (trineRoundPhaseFrame form hform S hSω A hAI b (τ, edge d)) =
      trineMaslovFramePlane (trineRoundPhaseFrame form hform T hTω B hBI b (τ, edge e))
    rw [trineRoundPhaseFrame_plane, trineRoundPhaseFrame_plane, hPlane b, hGauge]
  simp only [trineRoundPhasePrism, ContinuousMap.coe_mk, he]

end JainFirst.Pairwise.TrineAmbient

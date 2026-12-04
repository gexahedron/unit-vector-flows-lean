module

public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyProfiles
public import JainFirst.Pairwise.TrineSpatialGluingGaugeJetInverse

/-!
# Continuous chosen gauges with their original weighted sources retained

A continuous family of projector first jets produces a selected neighborhood
and a selected family of source equivalences. All six coefficient fields vary
in the supremum norm. The induced operators are read in the fixed ambient
raw-jet completion, with exact restriction identities for the actual domains.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "Pt" => ℝ × ℝ
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "Endo" => V →L[ℝ] V
local notation "Planes" => Bool → ℝ → Submodule ℝ V

/-- A local family of genuine source gauges together with all six norm-continuous
coefficient fields. The parameter space and all original plane assignments are retained. -/
structure ContinuousWeightedSourceGaugeFamily {α : Type*} [TopologicalSpace α]
    (P : α → Planes) (a₀ : α) where
  neighborhood : Set α
  isOpen_neighborhood : IsOpen neighborhood
  base_mem : a₀ ∈ neighborhood
  gauge : ∀ a : neighborhood, WeightedSourceGauge (P a₀) (P a.val)
  forwardField : neighborhood → Pt →ᵇ Endo
  longitudinalField : neighborhood → Pt →ᵇ Endo
  transverseField : neighborhood → Pt →ᵇ Endo
  inverseField : neighborhood → Pt →ᵇ Endo
  inverseLongitudinalField : neighborhood → Pt →ᵇ Endo
  inverseTransverseField : neighborhood → Pt →ᵇ Endo
  continuous_forward : Continuous forwardField
  continuous_longitudinal : Continuous longitudinalField
  continuous_transverse : Continuous transverseField
  continuous_inverse : Continuous inverseField
  continuous_inverseLongitudinal : Continuous inverseLongitudinalField
  continuous_inverseTransverse : Continuous inverseTransverseField
  forward_apply : ∀ a z, forwardField a z = (gauge a).forward.toFun z
  longitudinal_apply : ∀ a z, longitudinalField a z = fderiv ℝ (gauge a).forward.toFun z (1,0)
  transverse_apply : ∀ a z, transverseField a z = fderiv ℝ (gauge a).forward.toFun z (0,1)
  inverse_apply : ∀ a z, inverseField a z = (gauge a).inverse.toFun z
  inverseLongitudinal_apply : ∀ a z,
    inverseLongitudinalField a z = fderiv ℝ (gauge a).inverse.toFun z (1,0)
  inverseTransverse_apply : ∀ a z,
    inverseTransverseField a z = fderiv ℝ (gauge a).inverse.toFun z (0,1)
  base_forward : (gauge ⟨a₀, base_mem⟩).forward.toFun = fun _ ↦ 1

/-- The selected gauge family is constructed from continuous actual projector jets.
There is no uniform-bound hypothesis on the parameter family. -/
@[expose] def projectionContinuousWeightedSourceGaugeFamily {α : Type*} [TopologicalSpace α]
    (P : α → Planes) (p dp : α → Bool → ℝ →ᵇ Endo)
    (hContinuous : ∀ b, Continuous (fun a ↦ p a b))
    (hDerivativeContinuous : ∀ b, Continuous (fun a ↦ dp a b))
    (hSmooth : ∀ a b, ContDiff ℝ ∞ (p a b))
    (hDerivative : ∀ a b s, dp a b s = deriv (p a b) s)
    (hIdem : ∀ a b s, p a b s * p a b s = p a b s)
    (hPlane : ∀ a b s v, p a b s v = v ↔ v ∈ P a b s)
    (a₀ : α) : ContinuousWeightedSourceGaugeFamily P a₀ := by
  let U := projectionGaugeNeighborhood p a₀
  let C (a : U) (b : Bool) := projectionCorrectionProfile (p a₀ b) (p a.val b)
  let dC (a : U) (b : Bool) := projectionCorrectionDerivativeProfile
    (p a₀ b) (p a.val b) (dp a₀ b) (dp a.val b)
  have hc (b : Bool) : Continuous (fun a : U ↦ C a b) :=
    (((hContinuous b).comp continuous_subtype_val).sub continuous_const).mul continuous_const
  have hdc (b : Bool) : Continuous (fun a : U ↦ dC a b) :=
    ((((hDerivativeContinuous b).comp continuous_subtype_val).sub continuous_const).mul continuous_const).add
      ((((hContinuous b).comp continuous_subtype_val).sub continuous_const).mul continuous_const)
  have hs (a : U) (b : Bool) : ContDiff ℝ ∞ (C a b) :=
    ((hSmooth a.val b).sub (hSmooth a₀ b)).mul
      (((hSmooth a₀ b).add (hSmooth a₀ b)).sub contDiff_const)
  have hd (a : U) (b : Bool) (s : ℝ) : dC a b s = deriv (C a b) s :=
    projectionCorrectionDerivativeProfile_apply _ _ _ _
      ((hSmooth a₀ b).differentiable (by simp))
      ((hSmooth a.val b).differentiable (by simp))
      (hDerivative a₀ b) (hDerivative a.val b) s
  have hsmall (a : U) := projectionGaugeNeighborhood_small p a₀ a
  let G := projectionGaugeFamily P p dp hSmooth hDerivative hIdem hPlane a₀
  exact {
    neighborhood := U
    isOpen_neighborhood := isOpen_projectionGaugeNeighborhood p hContinuous a₀
    base_mem := mem_projectionGaugeNeighborhood p a₀
    gauge := G
    forwardField := fun a ↦ edgeGaugeField (C a)
    longitudinalField := fun a ↦ edgeGaugeLongitudinalField (dC a)
    transverseField := fun a ↦ edgeGaugeTransverseField (C a)
    inverseField := fun a ↦ edgeGaugeInverseField (C a)
    inverseLongitudinalField := fun a ↦ edgeGaugeInverseLongitudinalField (C a) (dC a)
    inverseTransverseField := fun a ↦ edgeGaugeInverseTransverseField (C a)
    continuous_forward := continuous_edgeGaugeField C hc
    continuous_longitudinal := continuous_edgeGaugeLongitudinalField dC hdc
    continuous_transverse := continuous_edgeGaugeTransverseField C hc
    continuous_inverse := continuous_edgeGaugeInverseField C hc hsmall
    continuous_inverseLongitudinal := (continuous_edgeGaugeInverseDerivativeFields C dC hc hdc hsmall).1
    continuous_inverseTransverse := (continuous_edgeGaugeInverseDerivativeFields C dC hc hdc hsmall).2
    forward_apply := fun a z ↦ by
      rw [projectionGaugeFamily_forward]
      rfl
    longitudinal_apply := fun a z ↦ by
      rw [projectionGaugeFamily_forward]
      exact (edgeGauge_derivative_fields (C a) (dC a) (hs a) (hd a) z).1.symm
    transverse_apply := fun a z ↦ by
      rw [projectionGaugeFamily_forward]
      exact (edgeGauge_derivative_fields (C a) (dC a) (hs a) (hd a) z).2.symm
    inverse_apply := fun a z ↦ by
      rw [projectionGaugeFamily_inverse]
      exact edgeGaugeInverseField_apply (C a) (hsmall a) z
    inverseLongitudinal_apply := fun a z ↦ by
      rw [projectionGaugeFamily_inverse]
      exact (edgeGauge_inverse_derivative_fields (C a) (dC a) (hs a) (hd a) (hsmall a) z).1.symm
    inverseTransverse_apply := fun a z ↦ by
      rw [projectionGaugeFamily_inverse]
      exact (edgeGauge_inverse_derivative_fields (C a) (dC a) (hs a) (hd a) (hsmall a) z).2.symm
    base_forward := projectionGaugeFamily_base_forward P p dp hSmooth hDerivative hIdem hPlane a₀ }


end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

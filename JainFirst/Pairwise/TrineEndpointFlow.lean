module

public import JainFirst.Pairwise.TrineEndpointLinearization
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint
import TauCeti.Analysis.ODE.Caratheodory
import all JainFirst.Pairwise.TrineEndpointLinearization
import all TauCeti.Geometry.Manifold.Flow.TimeDependent.RestPoint

/-!
# The actual Hamiltonian flow differential at the trine endpoints

The manifold variational equation and uniqueness for a linear ordinary
differential equation identify the native flow differential with the explicit
endpoint flow. Thus the finite-dimensional interpolation calculation applies
to the actual Hamiltonian flow, with no derivative-identification premise.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The native Hamiltonian flow from time zero for the actual interpolation. -/
def trineInterpolatedFlow (ε θ t : ℝ) : TrineProduct → TrineProduct :=
  timeDependentFlowOf
    (fun _ ↦ trineProductForm.hamiltonianVectorField (trineInterpolatedHamiltonian ε θ)) 0 t

private theorem trineInterpolatedField_smooth (ε θ : ℝ) :
    ContMDiff ((𝓘(ℝ)).prod I₃) (I₃).tangent 2
      (fun q : ℝ × TrineProduct ↦
        (⟨q.2, trineProductForm.hamiltonianVectorField
          (trineInterpolatedHamiltonian ε θ) q.2⟩ : TangentBundle I₃ TrineProduct)) := by
  have hV := ambientForm_nondegenerate.contMDiff_hamiltonianVectorField
    (n := 2) (by simp) ((contMDiff_trineInterpolatedHamiltonian ε θ).of_le (by norm_num))
  exact hV.comp contMDiff_snd

/-- The actual flow fixes all four endpoints at every time. -/
theorem trineInterpolatedFlow_endpoint (other input : Bool) (ε θ t : ℝ) :
    trineInterpolatedFlow ε θ t (globalArcEndPoint other input) =
      globalArcEndPoint other input :=
  timeDependentFlowOf_eq_self_of_forall_eq_zero
    ((trineInterpolatedField_smooth ε θ).of_le (by norm_num))
    (fun _ ↦ trineInterpolatedHamiltonian_vectorField_endpoint other input ε θ) 0 t

/-- The actual native flow differential, in the actual endpoint chart, is the
explicit six-dimensional flow. This holds for every real interpolation
parameter, time, scale and initial tangent vector. -/
theorem trineInterpolatedFlow_mfderiv_endpoint (other input : Bool) (ε θ t : ℝ)
    (v : Space) :
    mfderiv I₃ I₃ (trineInterpolatedFlow ε θ t) (globalArcEndPoint other input)
      (trineEndpointDerivative other input v) =
      trineEndpointDerivative other input
        (TrineHeightInterpolation.linearFlow (-ε * Real.cos (endAngle false input)) θ t v) := by
  let A : Space ≃L[ℝ] TrineArcFibre := trineEndpointDerivative other input
  let L := trineEndpointNativeLinearization other input ε θ
  let u (t : ℝ) : TrineArcFibre := mfderiv I₃ I₃ (trineInterpolatedFlow ε θ t)
    (globalArcEndPoint other input) (A v)
  let w (t : ℝ) : TrineArcFibre := A
    (TrineHeightInterpolation.linearFlow (-ε * Real.cos (endAngle false input)) θ t v)
  have hu (t : ℝ) : HasDerivAt u (L (u t)) t := by
    have h := (hasDerivAt_mfderiv_timeDependentFlowOf_of_forall_eq_zero
      (trineInterpolatedField_smooth ε θ)
      (fun _ ↦ trineInterpolatedHamiltonian_vectorField_endpoint other input ε θ) 0 t).clm_apply
        (hasDerivAt_const t (A v))
    simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero] at h
    convert! h using 1
  have hw (t : ℝ) : HasDerivAt w (L (w t)) t := by
    have h := A.hasFDerivAt.comp_hasDerivAt t
      (TrineHeightInterpolation.hasDerivAt_linearFlow
        (-ε * Real.cos (endAngle false input)) θ v t)
    have he : L (w t) = A
        (TrineHeightInterpolation.linearField (-ε * Real.cos (endAngle false input)) θ
          (TrineHeightInterpolation.linearFlow (-ε * Real.cos (endAngle false input)) θ t v)) :=
      trineEndpointNativeLinearization_conjugacy other input ε θ _
    rw [he]
    convert! h using 1
  have hzero : u 0 = w 0 := by
    simp only [u, w, trineInterpolatedFlow, mfderiv_timeDependentFlowOf_self,
      TrineHeightInterpolation.linearFlow_zero]
    rfl
  have he := (continuous_const : Continuous (fun _ : ℝ ↦ L)).eq_of_hasDerivAt_clm_apply
    hu hw hzero
  exact congrFun he t

/-- The true time-one differential sends no nonzero vector in the lower
coordinate tangent plane to the upper coordinate tangent plane whenever the
endpoint sine is nonzero. The chart and flow are the actual native ones. -/
theorem trineInterpolatedFlow_endpoint_planes_transverse
    (other input : Bool) (ε θ : ℝ)
    (hε : Real.sin (-ε * Real.cos (endAngle false input)) ≠ 0)
    {v : Space} (hlower : TrineHeightInterpolation.Lower v)
    (hupper : TrineHeightInterpolation.Upper
      ((trineEndpointDerivative other input).symm
        (mfderiv I₃ I₃ (trineInterpolatedFlow ε θ 1) (globalArcEndPoint other input)
          (trineEndpointDerivative other input v)))) : v = 0 := by
  rw [trineInterpolatedFlow_mfderiv_endpoint,
    ContinuousLinearEquiv.symm_apply_apply] at hupper
  exact TrineHeightInterpolation.lower_upper_eq_zero hε hlower hupper

/-- The endpoint transversality holds at all four actual chords for every
`0 < ε < π`, throughout the balanced-to-height interpolation. -/
theorem trineInterpolatedFlow_endpoint_planes_transverse_of_small
    (other input : Bool) {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) (θ : ℝ)
    {v : Space} (hlower : TrineHeightInterpolation.Lower v)
    (hupper : TrineHeightInterpolation.Upper
      ((trineEndpointDerivative other input).symm
        (mfderiv I₃ I₃ (trineInterpolatedFlow ε θ 1) (globalArcEndPoint other input)
          (trineEndpointDerivative other input v)))) : v = 0 := by
  apply trineInterpolatedFlow_endpoint_planes_transverse other input ε θ _ hlower hupper
  cases input <;>
    simp [endAngle, arcEnd, Real.sin_neg, (Real.sin_pos_of_pos_of_lt_pi hε hπ).ne']

/-- Native chord nondegeneracy throughout the interpolation: the true
time-one Hamiltonian differential maps no nonzero tangent vector of the
embedded trine to the embedded equatorial tangent plane. -/
theorem trineInterpolatedFlow_endpoint_nondegenerate
    (other input : Bool) {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) (θ : ℝ)
    (v : TangentSpace I₃ (globalArcEndPoint other input))
    (hlower : (trineArcBrane false).TangentAt (globalArcEndPoint other input) v)
    (hupper : (trineArcBrane true).TangentAt (globalArcEndPoint other input)
      (mfderiv I₃ I₃ (trineInterpolatedFlow ε θ 1) (globalArcEndPoint other input) v)) : v = 0 := by
  obtain ⟨w, rfl⟩ := (trineEndpointDerivative other input).surjective v
  have hlower' : TrineHeightInterpolation.Lower w :=
    (trineArcCoordinatePlane_false_iff w).mp
      ((trineEndpointDerivative_mem_tangentAt other input false w).mp hlower)
  rw [trineInterpolatedFlow_mfderiv_endpoint] at hupper
  have hupper' := (trineArcCoordinatePlane_true_iff _).mp
    ((trineEndpointDerivative_mem_tangentAt other input true _).mp hupper)
  have hw : w = 0 := trineInterpolatedFlow_endpoint_planes_transverse_of_small
    other input hε hπ θ hlower' (by
      rw [trineInterpolatedFlow_mfderiv_endpoint, ContinuousLinearEquiv.symm_apply_apply]
      exact hupper')
  rw [hw, map_zero]

end JainFirst.Pairwise.TrineAmbient

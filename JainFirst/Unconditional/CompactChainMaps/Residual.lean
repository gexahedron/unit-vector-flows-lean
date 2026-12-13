module
public import JainFirst.Pairwise.UpperHamiltonianMap
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Generic
import all JainFirst.Pairwise.UpperHamiltonianData
import all JainFirst.Pairwise.UpperHamiltonianMap

public import JainFirst.Pairwise.UpperHamiltonianChord
public import JainFirst.Pairwise.HamiltonianImageStripMaps
import all JainFirst.Pairwise.HamiltonianImageStripMaps
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The derivative of the upper transport intertwines the full residuals. -/

public noncomputable section

open JainFirst.NativeInterface.V2

open Bundle Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4.UpperTransport

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (A P : StripData form) (hform : form.IsNondegenerate)

local notation "Q" => ChordInterval × ChordInterval
local notation "S" => 𝓘(ℝ, ℝ × ℝ)

include hform

def pushTangent (t : ℝ) (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I (chordFlow A 0 t x) :=
  timeDependentFlowMFDerivEquiv (chordVectorField_complete A hform) (by simp)
    (chordVectorField_smooth A hform) 0 t x

theorem pushTangent_apply (t : ℝ) (x : M) (v : TangentSpace I x) :
    pushTangent A hform t x v = mfderiv I I (chordFlow A 0 t) x v :=
  timeDependentFlowMFDerivEquiv_apply (chordVectorField_complete A hform) (by simp)
    (chordVectorField_smooth A hform) 0 t x v

theorem pushTangent_symm (t : ℝ) (x : M) (v : TangentSpace I (chordFlow A 0 t x)) :
    (pushTangent A hform t x).symm v =
      (mfderiv I I (chordFlow A t 0) (chordFlow A 0 t x) v : E) :=
  timeDependentFlowMFDerivEquiv_symm_apply (chordVectorField_complete A hform) (by simp)
    (chordVectorField_smooth A hform) 0 t x v

omit hform

variable [I.Boundaryless] (hω : form.IsSymplectic)
local notation "nd" => hω.isNondegenerate
local notation "B" => upperFrameData A P hω

theorem residual_forward (v : C(Q, M))
    (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    (stripResidual B (forward A nd v) z : E) =
      pushTangent A nd z.2 (stripMap v z) (stripResidual P v z) := by
  obtain ⟨hs, ht⟩ := forward_derivatives A P hω v hv hz
  have hp := stripMap_forward A nd v (Ioo_subset_Icc_self hz)
  let y := stripMap (forward A nd v) z
  let e : E ≃L[ℝ] E := upperInverseTangent A nd y z.2
  have he (a : E) : e (mfderiv I I (chordFlow A 0 z.2) (stripMap v z) a) = a := by
    unfold e y
    rw [hp]
    exact reverse_forward_tangent A nd z.2 (stripMap v z) a
  have hy : chordFlow A z.2 0 y = stripMap v z := by
    unfold y
    rw [hp, chordFlow_trans A nd, chordFlow_self]
  have hres : e (chordFrameResidual B (forward A nd v) z) = chordFrameResidual P v z := by
    have hJ (a : E) : e ((B).complexStructure.tangentEndomorphism (z.2, y) a) =
        P.complexStructure.tangentEndomorphism (z.2, stripMap v z) (e a) := by
      have hh : e ((B).complexStructure.tangentEndomorphism (z.2, y) a) =
          P.complexStructure.tangentEndomorphism (z.2, chordFlow A z.2 0 y) (e a) :=
        upper_complex A P hω y z.2 a
      rw [hy] at hh
      exact hh
    unfold chordFrameResidual
    rw [map_add, hs, he, hJ, ht, he]
  apply e.injective
  rw [pushTangent_apply,he]
  exact hres

end JainFirst.Floer.V4.UpperTransport

module

public import JainFirst.Pairwise.TrineNormalizedEndAngle
public import JainFirst.Native.StripAnalysis.StripEuclideanProductCoordinates
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
import all JainFirst.Pairwise.TrineEndpointHessian
import all JainFirst.Pairwise.TrineArcCoefficients
import all JainFirst.Pairwise.TrineGlobalTransport

/-!
# Actual complex Euclidean frames at the four trine endpoints

The endpoint frame is the differential of the actual native chart, followed
by the three physical complex coordinates. It reads the frozen balanced
complex structure, rather than substituting the round product structure.
The normalized upper plane is obtained from the actual inverse Hamiltonian
flow; its spectral gap is therefore attached to these same coordinates.
-/

@[expose] public noncomputable section

open Complex Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "H" => EuclideanSpace ℂ (Fin 3)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The physical coordinates, with their genuine Euclidean complex norm. -/
def trineArcSpaceEuclideanCoordinates : Space ≃L[ℝ] H :=
  trineArcSpaceComplexCoordinates.toContinuousLinearEquiv.trans
    (stripEuclideanProductEquiv 3).symm

/-- The complex Euclidean readout of the actual endpoint tangent space. -/
def trineEndpointEuclideanFrame (other input : Bool) :
    TangentSpace I₃ (globalArcEndPoint other input) ≃L[ℝ] H :=
  (trineEndpointDerivative other input).symm.trans trineArcSpaceEuclideanCoordinates

/-- The fixed physical complex coordinates read the balanced model structure. -/
theorem trineArcSpaceEuclideanCoordinates_intertwines (v : Space) :
    trineArcSpaceEuclideanCoordinates (fullLinearJ v) =
      Complex.I • trineArcSpaceEuclideanCoordinates v := by
  apply (stripEuclideanProductEquiv 3).injective
  change trineArcSpaceComplexCoordinates (fullLinearJ v) =
    Complex.I • trineArcSpaceComplexCoordinates v
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [trineArcSpaceComplexCoordinates, Complex.equivRealProdCLM_symm_apply,
]

/-- These are symplectic coordinates for the displayed real six-coordinate form. -/
theorem trineArcSpaceEuclideanCoordinates_area (v w : Space) :
    (inner ℂ (trineArcSpaceEuclideanCoordinates v)
      (trineArcSpaceEuclideanCoordinates w)).im = area v w := by
  simp [trineArcSpaceEuclideanCoordinates, stripEuclideanProductEquiv,
    PiLp.inner_apply, Fin.sum_univ_succ, trineArcSpaceComplexCoordinates,
    Complex.equivRealProdCLM_symm_apply, Complex.mul_re,
    Complex.mul_im, area]
  ring

/-- The actual native chart derivative transports the frozen balanced `J`. -/
theorem trineEndpointDerivative_intertwines (other input : Bool) (v : Space) :
    globalStructure (globalArcEndPoint other input) (trineEndpointDerivative other input v) =
      trineEndpointDerivative other input (fullLinearJ v) := by
  have h := globalStructure_circleMap_transport other (axisPoint (endAngle false input))
    (axisPoint_mem_globalTube _) v
  have hD : (trineEndpointDerivative other input).toContinuousLinearMap =
      mfderiv IS I₃ (circleMap other) (axisPoint (endAngle false input)) :=
    (trineEndpointDerivative_eq_mfderiv other input).trans
      (trineArcChart_mfderiv_coe other false (axisPoint (endAngle false input)))
  change globalStructure (globalArcEndPoint other input)
    ((mfderiv IS I₃ (circleMap other) (axisPoint (endAngle false input))) v) =
      (mfderiv IS I₃ (circleMap other) (axisPoint (endAngle false input))) (fullLinearJ v) at h
  rw [← hD] at h
  exact h

/-- The literal endpoint Euclidean frame intertwines the actual frozen structure. -/
theorem trineEndpointEuclideanFrame_intertwines (other input : Bool)
    (v : TangentSpace I₃ (globalArcEndPoint other input)) :
    trineEndpointEuclideanFrame other input (globalStructure (globalArcEndPoint other input) v) =
      Complex.I • trineEndpointEuclideanFrame other input v := by
  obtain ⟨w, rfl⟩ := (trineEndpointDerivative other input).surjective v
  rw [trineEndpointDerivative_intertwines]
  change trineArcSpaceEuclideanCoordinates
    ((trineEndpointDerivative other input).symm (trineEndpointDerivative other input (fullLinearJ w))) =
      Complex.I • trineArcSpaceEuclideanCoordinates
        ((trineEndpointDerivative other input).symm (trineEndpointDerivative other input w))
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  exact trineArcSpaceEuclideanCoordinates_intertwines w

/-- The Euclidean imaginary Hermitian form is the native symplectic form. -/
theorem trineEndpointEuclideanFrame_area (other input : Bool)
    (v w : TangentSpace I₃ (globalArcEndPoint other input)) :
    (inner ℂ (trineEndpointEuclideanFrame other input v)
      (trineEndpointEuclideanFrame other input w)).im =
      trineProductForm.eval₂ (globalArcEndPoint other input) v w := by
  obtain ⟨a, rfl⟩ := (trineEndpointDerivative other input).surjective v
  obtain ⟨b, rfl⟩ := (trineEndpointDerivative other input).surjective w
  change (inner ℂ
    (trineArcSpaceEuclideanCoordinates ((trineEndpointDerivative other input).symm
      (trineEndpointDerivative other input a)))
    (trineArcSpaceEuclideanCoordinates ((trineEndpointDerivative other input).symm
      (trineEndpointDerivative other input b)))).im = _
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  exact (trineArcSpaceEuclideanCoordinates_area a b).trans
    (trineEndpointDerivative_area other input a b).symm

/-- The actual datum may vary away from the frozen neighbourhood. Its values
at the four common endpoints are read by the same, fixed Euclidean frames. -/
theorem trineEndpointEuclideanFrame_frozen_intertwines
    (D : StripData trineProductForm) (U : Set TrineProduct)
    (hU : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = globalStructure p v)
    (other input : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (v : TangentSpace I₃ (globalArcEndPoint other input)) :
    trineEndpointEuclideanFrame other input
      (D.complexStructure.tangentEndomorphism (t, globalArcEndPoint other input) v) =
        Complex.I • trineEndpointEuclideanFrame other input v := by
  rw [hJ t ht _ (hU (globalArcEndPoint_boundaries other input))]
  exact trineEndpointEuclideanFrame_intertwines other input v

/-- The normalized planes in the exact Euclidean fibre used by integer index theory. -/
def trineNormalizedEuclideanEndPlanes (ε : ℝ) (input : Bool) :
    Bool → ℝ → Submodule ℝ H :=
  fun b s ↦ (trineNormalizedEndPlanes ε input b s).map
    (stripEuclideanProductEquiv 3).symm.toLinearMap

/-- Changing only the fibre norm leaves precisely the computed end planes. -/
theorem trineNormalizedEuclideanEndPlanes_mem (ε : ℝ) (input b : Bool) (s : ℝ) (v : H) :
    v ∈ trineNormalizedEuclideanEndPlanes ε input b s ↔
      stripEuclideanProductEquiv 3 v ∈ trineNormalizedEndPlanes ε input b s := by
  exact Submodule.mem_map_equiv (trineNormalizedEndPlanes ε input b s)
    (e := (stripEuclideanProductEquiv 3).symm.toLinearEquiv)

/-- The upper Euclidean plane is the actual upper tangent transported by the
inverse Hamiltonian flow, not an independently chosen angled plane. -/
theorem trineEndpointEuclideanFrame_upper_iff (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian ε x)
    (other input : Bool) (s : ℝ) (v : TangentSpace I₃ (globalArcEndPoint other input)) :
    trineEndpointEuclideanFrame other input
      (mfderiv I₃ I₃ (chordFlow D 1 0) (globalArcEndPoint other input) v) ∈
        trineNormalizedEuclideanEndPlanes ε input true s ↔
      (trineArcBrane true).TangentAt (globalArcEndPoint other input) v := by
  obtain ⟨w, rfl⟩ := (trineEndpointDerivative other input).surjective v
  rw [trineNormalizedEuclideanEndPlanes_mem]
  exact trineEndAngle_upper_iff D ε hH other input s w

/-- The same Euclidean readout sends the literal lower tangent to the real locus. -/
theorem trineEndpointEuclideanFrame_lower_iff (other input : Bool) (ε s : ℝ)
    (v : TangentSpace I₃ (globalArcEndPoint other input)) :
    trineEndpointEuclideanFrame other input v ∈
        trineNormalizedEuclideanEndPlanes ε input false s ↔
      (trineArcBrane false).TangentAt (globalArcEndPoint other input) v := by
  obtain ⟨w, rfl⟩ := (trineEndpointDerivative other input).surjective v
  rw [trineNormalizedEuclideanEndPlanes_mem]
  change trineArcSpaceComplexCoordinates
    ((trineEndpointDerivative other input).symm (trineEndpointDerivative other input w)) ∈
      trineNormalizedEndPlanes ε input false s ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact trineEndAngle_lower_iff other input ε s w

/-- Both normalized Euclidean end models have actual inverses on a common
symmetric weight interval, including the negative weights used for index comparison. -/
theorem exists_trineNormalizedEuclideanEndOperator_invertible_small_weights {ε : ℝ}
    (hε : 0 < ε) (hπ : 2 * ε ≤ Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (input : Bool) (δ : ℝ), |δ| < κ →
      (Native.Slice.Block.stripConstantPrincipal (stripEuclideanPrincipal 3) δ
        (trineNormalizedEuclideanEndPlanes ε input) 4).IsInvertible := by
  obtain ⟨κ, hκ, hInv⟩ := exists_trineNormalizedEndOperator_invertible_small_weights hε hπ
  refine ⟨κ, hκ, fun input δ hδ ↦ ?_⟩
  have hC (v : Fin 3 → ℂ) :
      (stripEuclideanProductEquiv 3).symm (scalarStripDiagonalPrincipal v) =
        stripEuclideanPrincipal 3 ((stripEuclideanProductEquiv 3).symm v) := by
    apply (stripEuclideanProductEquiv 3).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, stripEuclideanProductEquiv_intertwines,
      ContinuousLinearEquiv.apply_symm_apply]
  exact (stripConstantPrincipal_properties_of_constantFibreEquiv
    (stripEuclideanProductEquiv 3).symm scalarStripDiagonalPrincipal
    (stripEuclideanPrincipal 3) hC δ (trineNormalizedEndPlanes ε input) 4).2.2.mp
      (hInv input δ hδ)

end JainFirst.Pairwise.TrineAmbient

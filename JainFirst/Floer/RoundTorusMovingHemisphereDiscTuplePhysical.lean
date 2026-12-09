module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleTube
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleTangent
public import JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.MinimalDiscSimplicity
import all JainFirst.Floer.Disc
import all TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-! Native physical frame, section, source jets and state variations in
the exact nested round model. Neither the old plane nor the old input
and output state is silently reused in another normed space. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineReindex
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 135000

local notation "X" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => triangleModel
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "φ" => coordinateDiffeomorph
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Eπ" => (Fin 3 → F)
local notation "E₃" => (F × (F × F))
local notation "R" => roundTorusMovingHemisphereDiscTupleLinear
private abbrev e : Eπ ≃L[ℝ] E₃ := (R).toContinuousLinearEquiv
local notation "Jπ" => potentialProductStructure (Fin 3)
local notation "J₃" => triangleProductStructure
local notation "B₀" => lowerBrane (0 : ℝ)
local notation "B₁" => trineArcBrane true
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc

/-- The actual target frame reverses the physical regrouping derivative
and re-expresses its output in the actual nested tangent model. -/
def roundTorusMovingHemisphereDiscTupleFrame {x : X} (b : TangentSpace Iπ x ≃L[ℝ] Eπ) :
    TangentSpace I₃ (φ x) ≃L[ℝ] E₃ :=
  (((φ).mfderivToContinuousLinearEquiv (by simp) x).symm.trans b).trans e

local notation "B'" => roundTorusMovingHemisphereDiscTupleFrame

/-- The actual transported frame reads the original vector in regrouped coordinates. -/
theorem roundTorusMovingHemisphereDiscTuple_frame_read {x : X}
    (b : TangentSpace Iπ x ≃L[ℝ] Eπ) (v : TangentSpace Iπ x) :
    B' b (mfderiv Iπ I₃ φ x v) = R (b v) := by
  rw [← (φ).mfderivToContinuousLinearEquiv_coe (by simp)]
  change R (b (((φ).mfderivToContinuousLinearEquiv (by simp) x).symm
    (((φ).mfderivToContinuousLinearEquiv (by simp) x) v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- The true round frame bounds use exactly the same bound after regrouping. -/
theorem roundTorusMovingHemisphereDiscTuple_frame_bounds {x : X}
    (b : TangentSpace Iπ x ≃L[ℝ] Eπ) (C : ℝ)
    (h : ∀ v, ‖b v‖ ≤ C * ‖tangentSpaceCastModel Iπ x v‖ ∧
      ‖tangentSpaceCastModel Iπ x v‖ ≤ C * ‖b v‖) (v' : TangentSpace I₃ (φ x)) :
    ‖B' b v'‖ ≤ C * ‖tangentSpaceCastModel I₃ (φ x) v'‖ ∧
      ‖tangentSpaceCastModel I₃ (φ x) v'‖ ≤ C * ‖B' b v'‖ := by
  obtain ⟨v, hv⟩ := ((φ).isInvertible_mfderiv (x := x) (by simp)).surjective v'
  rw [← hv, roundTorusMovingHemisphereDiscTuple_frame_read, roundTorusMovingHemisphereDiscTuple_mfderiv,
    (R).norm_map, (R).norm_map]
  exact h v

/-- The literal brane condition transports using the true tangent images. -/
theorem roundTorusMovingHemisphereDiscTuple_frame_tangent {x : X}
    (b : TangentSpace Iπ x ≃L[ℝ] Eπ) (P : ℂ → Submodule ℝ Eπ) (z : ℂ)
    (h : ∀ v, b v ∈ P z ↔ (B₀).TangentAt x v) (v' : TangentSpace I₃ (φ x)) :
    B' b v' ∈ roundTorusMovingHemisphereDiscTuplePlanes P z ↔ (B₁).TangentAt (φ x) v' := by
  obtain ⟨v, hv⟩ := ((φ).isInvertible_mfderiv (x := x) (by simp)).surjective v'
  rw [← hv, roundTorusMovingHemisphereDiscTuple_frame_read,
    roundTorusMovingHemisphereDiscTuplePlanes_mem, roundTorusMovingHemisphereDiscTuple_tangentAt]
  exact h v

/-- The genuine Cartesian Cauchy–Riemann readout in the nested frame. -/
theorem roundTorusMovingHemisphereDiscTuple_cartesian {u : ℂ → X}
    (hu : ContMDiffOn Iℂ Iπ ∞ u closedDisc) {z : ℂ} (hz : z ∈ closedDisc)
    (b : TangentSpace Iπ (u z) ≃L[ℝ] Eπ) :
    roundDiscPhysicalResidual (I := I₃) (φ ∘ u) z (B' b) J₃ =
      R (roundDiscPhysicalResidual (I := Iπ) u z b Jπ) := by
  unfold roundDiscPhysicalResidual
  let ℓ := tangentSpaceCastModel Iℂ z
  let d := mfderivWithin Iℂ Iπ u closedDisc z
  let b₀ := mfderiv Iπ I₃ φ (u z)
  have hd := mfderiv_comp_mfderivWithin z ((φ).mdifferentiable (by simp) (u z))
    ((hu.mdifferentiableOn (by simp)) z hz) (uniqueMDiffOn_closedDisc z hz)
  dsimp only
  rw [hd]
  change B' b (b₀ (d (ℓ.symm Complex.I)) - J₃ (φ (u z)) (b₀ (d (ℓ.symm 1)))) = _
  have hJ := ((SmoothAlmostComplexStructure.eq_pullback_iff φ J₃).1
    roundTorusMovingHemisphereDiscTuple_pullback) (u z) (d (ℓ.symm 1))
  change b₀ (Jπ (u z) (d (ℓ.symm 1))) = J₃ (φ (u z)) (b₀ (d (ℓ.symm 1))) at hJ
  rw [← hJ, ← b₀.map_sub]
  exact roundTorusMovingHemisphereDiscTuple_frame_read b _

/-- Literal source-field jets, with value and both Cartesian derivative slots. -/
theorem roundTorusMovingHemisphereDiscTuple_sourceJet {u : ℂ → X}
    (hu : ContMDiffOn Iℂ Iπ ∞ u closedDisc)
    (b : ∀ z, TangentSpace Iπ (u z) ≃L[ℝ] Eπ) (ξ : ∀ z : ℂ, TangentSpace Iℂ z) :
    EqOn
      (jet (fun z ↦ B' (b z) (mfderivWithin Iℂ I₃ (φ ∘ u) closedDisc z (ξ z))))
      (jet (fun z ↦ R (b z (mfderivWithin Iℂ Iπ u closedDisc z (ξ z))))) closedDisc := by
  have h : EqOn (fun z ↦ B' (b z) (mfderivWithin Iℂ I₃ (φ ∘ u) closedDisc z (ξ z)))
      (fun z ↦ R (b z (mfderivWithin Iℂ Iπ u closedDisc z (ξ z)))) closedDisc := by
    intro z hz
    dsimp only
    rw [mfderiv_comp_mfderivWithin z ((φ).mdifferentiable (by simp) (u z))
      ((hu.mdifferentiableOn (by simp)) z hz) (uniqueMDiffOn_closedDisc z hz)]
    exact roundTorusMovingHemisphereDiscTuple_frame_read (b z) _
  intro z hz
  simp only [surfaceJet, h hz, fderivWithin_congr' (𝕜 := ℝ) h hz]

/-- Represented state variations at their actual base point are read by
exactly the inverse of the transported physical frame. -/
theorem roundTorusMovingHemisphereDiscTuple_variation {f : ℝ → X} {x : X} (hx : f 0 = x)
    (b : TangentSpace Iπ x ≃L[ℝ] Eπ) (v : E₃)
    (hf : HasMFDerivAt 𝓘(ℝ) Iπ f 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (b.symm ((R).symm v)))) :
    HasMFDerivAt 𝓘(ℝ) I₃ (φ ∘ f) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight ((B' b).symm v)) := by
  subst x
  have hh := ((φ).mdifferentiable (by simp) (f 0)).hasMFDerivAt.comp 0 hf
  have he : ((1 : ℝ →L[ℝ] ℝ).smulRight ((B' b).symm v)) =
      (mfderiv Iπ I₃ φ (f 0)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (b.symm ((R).symm v))) := by
    apply ContinuousLinearMap.ext
    intro t
    change t • (((φ).mfderivToContinuousLinearEquiv (by simp) (f 0)) (b.symm ((R).symm v))) =
      mfderiv Iπ I₃ φ (f 0) (t • b.symm ((R).symm v))
    rw [map_smul]
    exact congrArg (fun w : E₃ ↦ t • w)
      (DFunLike.congr_fun ((φ).mfderivToContinuousLinearEquiv_coe (by simp) (x := f 0))
        (b.symm ((R).symm v)))
  rw [he]
  exact hh

end JainFirst.NativeInterface.V2

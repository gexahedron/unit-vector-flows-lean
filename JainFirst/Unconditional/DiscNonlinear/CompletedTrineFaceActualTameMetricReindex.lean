module

public import JainFirst.Pairwise.TrineSpatialMaslovBoundary
public import JainFirst.Pairwise.TrineReindexedData
public import JainFirst.Pairwise.TrineSpatialCompactTubeChart
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceTargetMetric
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformMetric

/-! Read the genuine native trine datum norm through its exact
product reindexing: both the tangent norm and the very same
two-form/complex pairing are transported, not changed. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Σπ" => sphereProductForm (Fin 3)

theorem trineMaslovToIndexed_model_norm
    (p : TrineProduct) (v : TangentSpace I₃ p) :
    ‖tangentSpaceCastModel Iπ (toPi p) (trineMaslovToIndexed p v)‖ =
      ‖tangentSpaceCastModel I₃ p v‖ := by
  have h : mfderiv I₃ Iπ toPi p v =
      trineSpatialFibreEquiv (show TrineArcFibre from v) := by
    rw [toPi_derivative]
    funext i
    fin_cases i <;> rfl
  rw [trineMaslovToIndexed_apply]
  change ‖(show Fin 3 → EuclideanSpace ℝ (Fin 2) from mfderiv I₃ Iπ toPi p v)‖ =
    ‖(show TrineArcFibre from v)‖
  exact (congrArg (fun a : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ ‖a‖) h).trans
    (norm_trineSpatialFibreEquiv (show TrineArcFibre from v))

theorem trineMaslovToIndexed_tame_pair
    (D : StripData trineProductForm) (t : ℝ) (p : TrineProduct)
    (v : TangentSpace I₃ p) :
    (Σπ).eval₂ (toPi p) (trineMaslovToIndexed p v)
      ((piData D).complexStructure.tangentEndomorphism (t,toPi p) (trineMaslovToIndexed p v)) =
      trineProductForm.eval₂ p v (D.complexStructure.tangentEndomorphism (t,p) v) := by
  have hTuple :
      (mfderiv Iπ I₃ toTuple (toPi p) (trineMaslovToIndexed p v) : TrineArcFibre) = v := by
    rw [trineMaslovToIndexed_apply, toTuple_derivative, toPi_derivative]
    rfl
  have h := toTuple_area (toPi p) (trineMaslovToIndexed p v)
    ((piData D).complexStructure.tangentEndomorphism (t,toPi p) (trineMaslovToIndexed p v))
  rw [piData_structure D] at h
  change trineProductForm.eval₂ (toTuple (toPi p))
    (show TrineArcFibre from mfderiv Iπ I₃ toTuple (toPi p) (trineMaslovToIndexed p v))
    (D.complexStructure.tangentEndomorphism (t,toTuple (toPi p))
      (show TrineArcFibre from mfderiv Iπ I₃ toTuple (toPi p) (trineMaslovToIndexed p v))) = _ at h
  rw [hTuple,toTuple_toPi] at h
  exact h.symm

theorem exists_trine_original_model_norm_le_tame (D : StripData trineProductForm) :
    ∃ B > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ (p : TrineProduct) (v : TangentSpace I₃ p),
      ‖tangentSpaceCastModel I₃ p v‖ ≤ B * Real.sqrt (trineProductForm.eval₂ p v
        (D.complexStructure.tangentEndomorphism (t,p) v)) := by
  obtain ⟨B,hB,h⟩ := exists_sphere_product_model_norm_le_original_tame (Fin 3) (piData D)
  refine ⟨B,hB,fun t ht p v ↦ ?_⟩
  have hv := h t ht (toPi p) (trineMaslovToIndexed p v)
  change ‖tangentSpaceCastModel Iπ (toPi p) (trineMaslovToIndexed p v)‖ ≤ _ at hv
  rw [trineMaslovToIndexed_model_norm,trineMaslovToIndexed_tame_pair] at hv
  exact hv

theorem exists_trine_original_tame_norm_le_model (D : StripData trineProductForm) :
    ∃ B > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ (p : TrineProduct) (v : TangentSpace I₃ p),
      Real.sqrt (trineProductForm.eval₂ p v
        (D.complexStructure.tangentEndomorphism (t,p) v)) ≤ B*‖tangentSpaceCastModel I₃ p v‖ := by
  obtain ⟨B,hB,h⟩ := exists_original_tame_norm_le_sphere_product_model (Fin 3) (piData D)
  refine ⟨B,hB,fun t ht p v ↦ ?_⟩
  have hv := h t ht (toPi p) (trineMaslovToIndexed p v)
  rw [trineMaslovToIndexed_model_norm,trineMaslovToIndexed_tame_pair] at hv
  exact hv

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_original_model_norm_le_tame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_original_model_norm_le_tame

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_original_tame_norm_le_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_original_tame_norm_le_model

module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedDomain
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! Literal indexed readouts on the original raw first jets and product
target. The checked closure decomposition retains each of the three jet
slots for each of the three actual factors. -/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 145000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "T" => (F × F × F)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "e" => roundTorusMovingHemisphereDiscIndexedLinear
local notation "g" => roundTorusMovingHemisphereDiscIndexedTupleEquiv (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "H" => roundTorusMovingHemisphereDiscIndexedTargetEquiv (q := q)
local notation "P" => roundTorusMovingHemisphereDiscNativePlanes
local notation "Q" => roundDiscEquatorNativePlanes
local notation "R₂" => (fun z ↦ Submodule.prod (Q z) (Q z))
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc

theorem roundTorusMovingHemisphereDiscIndexedLinear_symm_apply (w : T) :
    (e).symm w = ![w.1, w.2.1, w.2.2] := by
  apply (e).injective
  rw [(e).apply_symm_apply, roundTorusMovingHemisphereDiscIndexedLinear_apply]
  rfl

theorem roundTorusMovingHemisphereDiscIndexedDomainEquiv_represented (x : U) {ξ : ℂ → E}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hx : (x.val : ℂ → E × E × E) =ᵐ[μ] jet ξ) :
    ((G x).1.val : ℂ → F × F × F) =ᵐ[μ] jet (fun z ↦ ξ z 0) ∧
      ((G x).2.1.val : ℂ → F × F × F) =ᵐ[μ] jet (fun z ↦ ξ z 1) ∧
      ((G x).2.2.val : ℂ → F × F × F) =ᵐ[μ] jet (fun z ↦ ξ z 2) := by
  have hslots := compactDiscRawSlotMapLp_represented (e).toContinuousLinearMap x.val hξ hx
  rw [← roundTorusMovingHemisphereDiscIndexedTupleEquiv_val x] at hslots
  have hD : ContDiffOn ℝ ∞ ((e) ∘ ξ) closedDisc := (e).toContinuousLinearMap.contDiff.comp_contDiffOn hξ
  have h₁ := roundDiscProduct_represented_factors («P» := P) («Q» := R₂) (g x) hD hslots
  have h₂ := roundDiscProduct_represented_factors («P» := Q) («Q» := Q)
    ((roundDiscProductDomainEquiv P R₂) (g x)).2
    ((ContinuousLinearMap.snd ℝ F (F × F)).contDiff.comp_contDiffOn hD) h₁.2
  have he : (e) ∘ ξ = fun z ↦ (ξ z 0, ξ z 1, ξ z 2) :=
    funext fun z ↦ roundTorusMovingHemisphereDiscIndexedLinear_apply (ξ z)
  rw [he] at h₁ h₂
  exact ⟨h₁.1, h₂.1, h₂.2⟩

/-- Literal pointwise representation of the indexed target join. -/
theorem roundTorusMovingHemisphereDiscIndexedTargetEquiv_symm_ae
    (v : Lp F q μ × Lp F q μ × Lp F q μ) :
    (H).symm v =ᵐ[μ] fun z ↦ ![v.1 z, v.2.1 z, v.2.2 z] := by
  let v₂ := (roundDiscProductLpEquiv («E» := F) («F» := F) (p := (q : ℝ≥0∞)) μ).symm v.2
  let v₃ := (roundDiscProductLpEquiv («E» := F) («F» := F × F) (p := (q : ℝ≥0∞)) μ).symm (v.1, v₂)
  let m := (e).symm.toContinuousLinearMap
  have h : (H).symm v = m.compLpL q μ v₃ := by
    unfold roundTorusMovingHemisphereDiscIndexedTargetEquiv roundTorusMovingHemisphereDiscIndexedTupleTargetEquiv
    rfl
  rw [h]
  filter_upwards [m.coeFn_compLpL v₃, roundDiscProductLpJoinL_ae μ (v.1, v₂),
    roundDiscProductLpJoinL_ae μ v.2] with z h₀ h₁ h₂
  rw [h₀, show v₃ z = (v.1 z, v₂ z) from h₁, show v₂ z = (v.2.1 z, v.2.2 z) from h₂]
  exact roundTorusMovingHemisphereDiscIndexedLinear_symm_apply _

end JainFirst.NativeInterface.V2

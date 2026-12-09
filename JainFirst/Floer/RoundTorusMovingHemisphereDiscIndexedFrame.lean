module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedTube
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscBoundaryFrame
public import JainFirst.Floer.RoundDiscProductEquatorCircleTangent
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscBoundaryFrame
import all JainFirst.Floer.RoundDiscProductEquatorBoundaryFrame
import all JainFirst.Floer.RoundDiscProductEquatorCircleTangent
import all JainFirst.Floer.RoundDiscProductEquatorPhysical

/-! Indexed physical frame of the selected moving hemisphere and its
two genuinely constant equators, in the original lower tangent model. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 150000

open JainFirst.Native.Slice.Block

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "X" => (Fin 3 → UnitSphere)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "K" => closedDisc
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "c" => roundDiscEquatorNativeMap
local notation "fm" => roundTorusMovingHemisphereDiscNativeFrame
local notation "fc" => roundDiscEquatorNativeFrame
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap

/-- Coordinatewise physical frame on the genuine product. -/
def roundTorusMovingHemisphereDiscIndexedFactorFrames (hq : 2 < q) (a : Fin 3 → Circle)
    (x : U) (z : ℂ) : Fin 3 → (F ≃L[ℝ] F) :=
  ![((tangentSpaceCastModel (𝓡 2) (m hq (a 0) (G x).1 z)).symm.trans (fm hq (a 0) (G x).1 z)),
    ((tangentSpaceCastModel (𝓡 2) (c hq (a 1) (G x).2.1 z)).symm.trans (fc hq (a 1) (G x).2.1 z)),
    ((tangentSpaceCastModel (𝓡 2) (c hq (a 2) (G x).2.2 z)).symm.trans (fc hq (a 2) (G x).2.2 z))]

local notation "b" => roundTorusMovingHemisphereDiscIndexedFactorFrames

/-- The selected frame in the exact original indexed tangent space. -/
def roundTorusMovingHemisphereDiscIndexedFrame (hq : 2 < q) (a : Fin 3 → Circle) (x : U) (z : ℂ) :
    TangentSpace Iπ (u hq a x z) ≃L[ℝ] E :=
  (tangentSpaceCastModel Iπ _).trans (ContinuousLinearEquiv.piCongrRight (b hq a x z))

local notation "fr" => roundTorusMovingHemisphereDiscIndexedFrame

theorem roundTorusMovingHemisphereDiscIndexedFrame_apply (hq : 2 < q) (a : Fin 3 → Circle)
    (x : U) (z : ℂ) (v : TangentSpace Iπ (u hq a x z)) :
    fr hq a x z v =
      ![fm hq (a 0) (G x).1 z (v 0), fc hq (a 1) (G x).2.1 z (v 1),
        fc hq (a 2) (G x).2.2 z (v 2)] := by
  unfold roundTorusMovingHemisphereDiscIndexedFrame roundTorusMovingHemisphereDiscIndexedFactorFrames
  funext i
  fin_cases i <;> rfl

theorem roundTorusMovingHemisphereDiscIndexedFrame_symm_apply (hq : 2 < q) (a : Fin 3 → Circle)
    (x : U) (z : ℂ) (v : E) :
    ((fr hq a x z).symm v : E) =
      ![(fm hq (a 0) (G x).1 z).symm (v 0), (fc hq (a 1) (G x).2.1 z).symm (v 1),
        (fc hq (a 2) (G x).2.2 z).symm (v 2)] := by
  unfold roundTorusMovingHemisphereDiscIndexedFrame roundTorusMovingHemisphereDiscIndexedFactorFrames
  funext i
  fin_cases i <;> rfl

/-- Natural compact slice before any marked-chart shrinking. -/
def roundTorusMovingHemisphereDiscIndexedAmbientRegion (hq : 2 < q) : Set U :=
  G ⁻¹' (roundTorusMovingHemisphereDiscNativeRegion hq ×ˢ
    roundDiscEquatorNativeRegion hq ×ˢ roundDiscEquatorNativeRegion hq)

theorem exists_roundTorusMovingHemisphereDiscIndexedFrame_bounds (hq : 2 < q) (a : Fin 3 → Circle) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ roundTorusMovingHemisphereDiscIndexedAmbientRegion hq, ∀ z ∈ K,
      ∀ v : TangentSpace Iπ (u hq a x z),
        ‖fr hq a x z v‖ ≤ C * ‖tangentSpaceCastModel Iπ _ v‖ ∧
        ‖tangentSpaceCastModel Iπ _ v‖ ≤ C * ‖fr hq a x z v‖ := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_roundTorusMovingHemisphereDiscNativeFrame_bounds hq (a 0)
  obtain ⟨C₁, _, h₁⟩ := exists_roundDiscEquatorNativeFrame_bounds hq (a 1)
  obtain ⟨C₂, _, h₂⟩ := exists_roundDiscEquatorNativeFrame_bounds hq (a 2)
  let C := max C₀ (max C₁ C₂)
  have hc : 0 < C := hC₀.trans_le (le_max_left _ _)
  let k : Fin 3 → ℝ := ![C₀, C₁, C₂]
  have hk (i : Fin 3) : k i ≤ C := by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hc, fun x hx z hz v ↦ ?_⟩
  let v₀ : E := v
  let w : E := fr hq a x z v
  have h (i : Fin 3) : ‖w i‖ ≤ k i * ‖v₀ i‖ ∧ ‖v₀ i‖ ≤ k i * ‖w i‖ := by
    change ‖fr hq a x z v i‖ ≤ k i * ‖v₀ i‖ ∧ ‖v₀ i‖ ≤ k i * ‖fr hq a x z v i‖
    rw [roundTorusMovingHemisphereDiscIndexedFrame_apply]
    fin_cases i
    · exact h₀ (G x).1 hx.1 z hz (v₀ 0)
    · exact h₁ (G x).2.1 hx.2.1 ⟨z, hz⟩ (v₀ 1)
    · exact h₂ (G x).2.2 hx.2.2 ⟨z, hz⟩ (v₀ 2)
  change ‖w‖ ≤ C * ‖v₀‖ ∧ ‖v₀‖ ≤ C * ‖w‖
  constructor
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    exact (h i).1.trans ((mul_le_mul_of_nonneg_right (hk i) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm v₀ i) hc.le))
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    exact (h i).2.trans ((mul_le_mul_of_nonneg_right (hk i) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) hc.le))

end JainFirst.NativeInterface.V2

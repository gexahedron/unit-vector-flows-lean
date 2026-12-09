module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTrine
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells
import all JainFirst.PaperFaithful.Pearl2.TrineShearMorse

/-! A concrete auxiliary Morse field has a finite actual passage from the top to the minimum. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

private def passageVector (s : ℝ) : Fin 4 → ℝ := ![1, 0, 0, s]

private theorem passageVector_ne_zero (s : ℝ) : passageVector s ≠ 0 := by
  intro h
  have he := congrFun h (0 : Fin 4)
  norm_num [passageVector] at he

private def passagePoint (s : ℝ) : ProjectiveTrine :=
  Projectivization.mk ℝ (passageVector s) (passageVector_ne_zero s)

private theorem passagePoint_affine (s : ℝ) : passagePoint s ∈ affineOpen 0 := by
  rw [passagePoint, mk_mem_affineOpen_iff]
  norm_num [passageVector]

private theorem passagePoint_chart (s : ℝ) : affineChart 0 (passagePoint s) = ![0, 0, s] := by
  rw [passagePoint, affineChart_mk]
  ext j
  fin_cases j <;> norm_num [passageVector]

private theorem adaptiveFlow_between_passagePoints :
    ∃ T : ℝ, 0 < T ∧ adaptiveFlow T (passagePoint 1) = passagePoint (1 / 2) := by
  let q := passagePoint 1
  let h (t : ℝ) := affineChart 0 (adaptiveFlow t q) (2 : Fin 3)
  have hq : q ∈ affineOpen 0 := passagePoint_affine 1
  have hcell (t : ℝ) : adaptiveFlow t q ∈ affineOpen 0 := (adaptiveFlow_affineOpen 0 q t).2 hq
  have hstable : q ∈ adaptiveFlow.stableSet (coordinateLine 0) :=
    (adaptiveFlow_stable_flags 0 q).2 ⟨hq, fun i hi ↦ (Fin.not_lt_zero i hi).elim⟩
  have hflow : Continuous (fun t : ℝ ↦ adaptiveFlow t q) := adaptiveFlow.continuous continuous_id continuous_const
  have hcontinuous : Continuous h := by
    apply continuous_iff_continuousAt.2
    intro t
    have hχ := (continuousOn_affineChart (0 : Fin 4)).continuousAt
      ((isOpen_affineOpen 0).mem_nhds (hcell t))
    have he := (continuous_apply (2 : Fin 3)).continuousAt.comp hχ
    exact ContinuousAt.comp (f := fun s : ℝ ↦ adaptiveFlow s q) (x := t) he hflow.continuousAt
  have hlimit : Tendsto h atTop (𝓝 0) := by
    have hχ := (continuousOn_affineChart (0 : Fin 4)).continuousAt
      ((isOpen_affineOpen 0).mem_nhds (coordinateLine_affineOpen 0))
    have he := (continuous_apply (2 : Fin 3)).continuousAt.comp hχ
    simpa [h, comp_def, coordinateLine, affineChart_mk_single] using he.tendsto.comp (Flow.mem_stableSet.1 hstable)
  have hinit : h 0 = 1 := by
    change affineChart 0 (adaptiveFlow 0 q) (2 : Fin 3) = 1
    rw [Flow.map_zero_apply]
    change affineChart 0 (passagePoint 1) (2 : Fin 3) = 1
    rw [passagePoint_chart]
    rfl
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlimit.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  obtain ⟨T, hT, hhalf⟩ := intermediate_value_Icc' ht hcontinuous.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (h t) (h 0) from ⟨ht'.le, hinit.symm ▸ (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩)
  have hpos : 0 < T := lt_of_le_of_ne hT.1 (fun he ↦ by rw [← he, hinit] at hhalf; norm_num at hhalf)
  refine ⟨T, hpos, (affineChart (0 : Fin 4)).injOn ?_ ?_ ?_⟩
  · rw [affineChart_source]
    exact hcell T
  · rw [affineChart_source]
    exact passagePoint_affine _
  · rw [passagePoint_chart]
    ext j
    fin_cases j
    · change affineChart 0 (adaptiveFlow T q) (0 : Fin 3) = 0
      apply (affineChart_zero_iff_not_mem_affineOpen 0 (hcell T) 0).2
      rw [adaptiveFlow_affineOpen]
      change passagePoint 1 ∉ affineOpen (1 : Fin 4)
      simp [passagePoint, passageVector, mk_mem_affineOpen_iff]
    · change affineChart 0 (adaptiveFlow T q) (1 : Fin 3) = 0
      apply (affineChart_zero_iff_not_mem_affineOpen 0 (hcell T) 1).2
      rw [adaptiveFlow_affineOpen]
      change passagePoint 1 ∉ affineOpen (2 : Fin 4)
      simp [passagePoint, passageVector, mk_mem_affineOpen_iff]
    · exact hhalf

private def passageLinear : (Fin 4 → ℝ) ≃ₗ[ℝ] Fin 4 → ℝ where
  toFun v := ![v 0 + v 3, v 1, v 2, v 0 / 2 + v 3]
  invFun v := ![2 * (v 0 - v 3), v 1, v 2, 2 * v 3 - v 0]
  left_inv v := by ext j; fin_cases j <;> simp <;> ring
  right_inv v := by ext j; fin_cases j <;> simp <;> ring
  map_add' u v := by ext j; fin_cases j <;> simp <;> ring
  map_smul' r v := by ext j; fin_cases j <;> simp <;> ring

private def attachmentCoordinates : TrineLevel ≃ₘ⟮𝕀, 𝕀⟯ ProjectiveTrine :=
  trineShearCoordinates.trans (mapDiffeomorph passageLinear ∞)

private theorem attachmentCoordinates_top : attachmentCoordinates p₃ = passagePoint 1 := by
  change mapDiffeomorph passageLinear ∞ (trineShearCoordinates p₃) = passagePoint 1
  rw [trineShearCoordinates_point]
  simp only [coe_mapDiffeomorph, coordinateLine, map_mk, passagePoint]
  rw [mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext j
  fin_cases j <;> norm_num [passageLinear, passageVector, Pi.single_apply]

private theorem attachmentCoordinates_minimum : attachmentCoordinates p₀ = passagePoint (1 / 2) := by
  change mapDiffeomorph passageLinear ∞ (trineShearCoordinates p₀) = passagePoint (1 / 2)
  rw [trineShearCoordinates_point]
  simp only [coe_mapDiffeomorph, coordinateLine, map_mk, passagePoint]
  rw [mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext j
  fin_cases j <;> norm_num [passageLinear, passageVector, Pi.single_apply]

/-- The actual auxiliary Morse function on the same trine manifold. -/
def topAttachmentMorseFunction : TrineLevel → ℝ := rp3Function ∘ attachmentCoordinates

def topAttachmentAuxField (q : TrineLevel) : TangentSpace 𝕀 q :=
  VectorField.mpullback 𝕀 𝕀 attachmentCoordinates adaptiveField q

theorem topAttachmentMorseFunction_isMorse : IsMorse 𝕀 topAttachmentMorseFunction :=
  isMorse_comp_models rp3_isMorse attachmentCoordinates

theorem topAttachmentAuxField_adapted : IsAdaptedPseudoGradient topAttachmentMorseFunction topAttachmentAuxField :=
  adapted_mpullback adaptiveField_adapted attachmentCoordinates

/-- In the auxiliary geometric datum the original top and minimum are
ordinary points on a single finite flow segment with its actual time. -/
theorem topAttachmentAuxField_exists_positive_time :
    ∃ T : ℝ, 0 < T ∧ topAttachmentAuxField_adapted.flow T p₃ = p₀ := by
  obtain ⟨T, ht, hg⟩ := adaptiveFlow_between_passagePoints
  refine ⟨T, ht, attachmentCoordinates.injective ?_⟩
  have h := flow_apply topAttachmentAuxField_adapted adaptiveField_adapted attachmentCoordinates
    (attachmentCoordinates.mfderiv_apply_mpullback (by simp) adaptiveField) T p₃
  change adaptiveFlow T (attachmentCoordinates p₃) =
    attachmentCoordinates (topAttachmentAuxField_adapted.flow T p₃) at h
  rw [attachmentCoordinates_top, hg, ← attachmentCoordinates_minimum] at h
  exact h.symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

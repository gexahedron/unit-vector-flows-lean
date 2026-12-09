module

public import JainFirst.NativeInterface.V2.NormalizedDomainChart
public import JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.NormalizedDomainChart
import all JainFirst.NativeInterface.V2.QuadrilateralReflection

/-! The moving angle is a coordinate for actual normalized quadrilaterals. -/

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

/-- The moving-angle interval for the normalized four-marked domain. -/
def quadrilateralAngleInterval : Set ℝ := Ioo (2 * Real.pi / 3) (4 * Real.pi / 3)

theorem isOpen_quadrilateralAngleInterval : IsOpen quadrilateralAngleInterval := isOpen_Ioo

private def quadrilateralAngles (θ : ℝ) : Fin 4 → ℝ := ![0, 2 * Real.pi / 3, θ, 4 * Real.pi / 3]

private def normalizedQuadrilateralOfMem (θ : ℝ) (h : θ ∈ quadrilateralAngleInterval) :
    NormalizedDomain 3 := by
  have hθ : 2 * Real.pi / 3 < θ ∧ θ < 4 * Real.pi / 3 := h
  refine ⟨{ angle := quadrilateralAngles θ
            angle_nonneg := ?_
            angle_lt := ?_
            ordered := ?_ }, rfl, rfl, ?_⟩
  · intro i
    fin_cases i <;> simp [quadrilateralAngles] <;> linarith [Real.pi_pos, hθ.1]
  · intro i
    fin_cases i <;> simp [quadrilateralAngles] <;> linarith [Real.pi_pos, hθ.2]
  · rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> simp [quadrilateralAngles] <;> linarith [Real.pi_pos, hθ.1, hθ.2]
  · intro i hi
    have he : i = 1 := Fin.ext hi
    subst i
    rfl

/-- The actual marked quadrilateral with the prescribed moving angle. The
ambient argument gives total functions for within-derivatives on the interval. -/
def normalizedQuadrilateralAt (θ : ℝ) : NormalizedDomain 3 := by
  classical
  exact if h : θ ∈ quadrilateralAngleInterval then normalizedQuadrilateralOfMem θ h
    else normalizedQuadrilateralOfMem Real.pi (show 2 * Real.pi / 3 < Real.pi ∧ Real.pi < 4 * Real.pi / 3
      from ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)

theorem normalizedQuadrilateralAt_angle {θ : ℝ} (h : θ ∈ quadrilateralAngleInterval) :
    (normalizedQuadrilateralAt θ).val.angle = ![0, 2 * Real.pi / 3, θ, 4 * Real.pi / 3] := by
  rw [normalizedQuadrilateralAt, dite_eq_left h]
  rfl

theorem normalizedQuadrilateral_movingAngle_mem (d : NormalizedDomain 3) :
    d.val.angle 2 ∈ quadrilateralAngleInterval :=
  normalizedQuadrilateral_angle_two d

theorem normalizedQuadrilateralAt_movingAngle {θ : ℝ} (h : θ ∈ quadrilateralAngleInterval) :
    (normalizedQuadrilateralAt θ).val.angle 2 = θ := by
  rw [normalizedQuadrilateralAt_angle h]
  rfl

theorem normalizedQuadrilateralAt_of_normalized (d : NormalizedDomain 3) :
    normalizedQuadrilateralAt (d.val.angle 2) = d := by
  apply Subtype.ext
  apply domain_ext
  rw [normalizedQuadrilateralAt_angle (normalizedQuadrilateral_movingAngle_mem d)]
  funext i
  fin_cases i
  · exact d.property.1.symm
  · exact (d.property.2.2 1 rfl).symm
  · rfl
  · exact d.property.2.1.symm

theorem normalizedQuadrilateralAt_angle_contDiffOn :
    ContDiffOn ℝ ∞ (fun θ ↦ (normalizedQuadrilateralAt θ).val.angle) quadrilateralAngleInterval := by
  have h : ContDiff ℝ ∞ quadrilateralAngles := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
  exact h.contDiffOn.congr fun _ hθ ↦ normalizedQuadrilateralAt_angle hθ

theorem normalizedQuadrilateralAt_puncture_continuousOn (i : Fin 4) :
    ContinuousOn (fun θ ↦ (normalizedQuadrilateralAt θ).val.puncture i) quadrilateralAngleInterval := by
  have h : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) := by fun_prop
  exact h.comp_continuousOn ((continuous_apply i).comp_continuousOn
    normalizedQuadrilateralAt_angle_contDiffOn.continuousOn)

end JainFirst.NativeInterface.V2

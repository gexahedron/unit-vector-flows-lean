module

public import JainFirst.Floer.QuadrilateralCayleyBaseline
public import JainFirst.Floer.TwoInputCayleyInheritance
public import JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.Floer.QuadrilateralCayleyBaseline
import all JainFirst.Floer.TwoInputCayleyInheritance
import all JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.NativeInterface.V2.CommonOutputSewingGaugeFormula
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeRawInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.StableNormalization

/-! The global normalized coordinate and two disjoint enlarged sewing intervals. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

theorem quadrilateralCayleyStep_eq (d : NormalizedDomain 3) :
    quadrilateralCayleyStep d = oneNodeNormalizedScale d * oneNodeCayleyGap := by
  change _ = ((boundaryCayleyCoordinate (d.val.angle 2) - a) / separation) * separation
  rw [div_mul_cancel₀ _ separation_pos.ne']
  rfl

theorem oneNodeNormalizedScale_lt_one (d : NormalizedDomain 3) : oneNodeNormalizedScale d < 1 := by
  have h := quadrilateralCayleyStep_lt_gap d
  rw [quadrilateralCayleyStep_eq] at h
  have h' : oneNodeNormalizedScale d * oneNodeCayleyGap < 1 * oneNodeCayleyGap := by simpa using h
  exact lt_of_mul_lt_mul_right h' oneNodeCayleyGap_pos.le

theorem quadrilateralCayleyCenter_first (d : NormalizedDomain 3) (i : Fin 4) :
    quadrilateralCayleyCenter d i = firstParentCayleyCenter (oneNodeNormalizedScale d) i := by
  fin_cases i
  · rfl
  · rfl
  · change a + quadrilateralCayleyStep d = a + oneNodeNormalizedScale d * oneNodeCayleyGap
    rw [quadrilateralCayleyStep_eq]
  · rfl

namespace CommonOutputSewing

/-- The recovered second sewing parameter on the entire normalized interval. -/
def secondInputRecoveredParameter (d : NormalizedDomain 3) : ℝ :=
  ((1 + oneNodeCayleyGap) / 2) * ((1 - oneNodeNormalizedScale d) / oneNodeNormalizedScale d)

theorem secondInputRecoveredParameter_pos (d : NormalizedDomain 3) : 0 < secondInputRecoveredParameter d :=
  mul_pos (by linarith [oneNodeCayleyGap_pos]) (div_pos (sub_pos.mpr (oneNodeNormalizedScale_lt_one d))
    (oneNodeNormalizedScale_pos d))

theorem secondInputRecoveredParameter_family_contDiff {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set A} {d : A → NormalizedDomain 3}
    (hd : ContDiffOn ℝ ∞ (fun x ↦ (d x).val.angle 2) U) :
    ContDiffOn ℝ ∞ (fun x ↦ secondInputRecoveredParameter (d x)) U := by
  have hs := oneNodeNormalizedScale_family_contDiff hd
  exact contDiffOn_const.mul
    ((contDiffOn_const.sub hs).div hs fun _ _ ↦ (oneNodeNormalizedScale_pos _).ne')

theorem secondInputDilationLinear_recovered (d : NormalizedDomain 3) :
    secondInputDilationLinear (secondInputRecoveredParameter d) =
      (1 - oneNodeNormalizedScale d) / oneNodeNormalizedScale d := by
  unfold secondInputDilationLinear secondInputRecoveredParameter
  have hn : 1 + oneNodeCayleyGap ≠ 0 := by linarith [oneNodeCayleyGap_pos]
  field_simp [hn]

theorem oneNodeNormalizedScale_secondParent (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    oneNodeNormalizedScale (secondInputParent r hr hr') = 1 / (1 + secondInputDilation r hr) := by
  let s := secondInputDilation r hr
  have h₀ : 1 + s ≠ 0 := by linarith [secondInputDilation_pos r hr]
  have Δ₀ : oneNodeCayleyGap ≠ 0 := oneNodeCayleyGap_pos.ne'
  change (boundaryCayleyCoordinate ((secondInputParent r hr hr').val.angle 2) - a) / separation = _
  rw [secondInputParent_movingAngle, boundaryCayleyCoordinate_angle]
  change (b - s / (1 + s) * oneNodeCayleyGap - a) / oneNodeCayleyGap = 1 / (1 + s)
  rw [show b - s / (1 + s) * oneNodeCayleyGap - a =
      oneNodeCayleyGap - s / (1 + s) * oneNodeCayleyGap by change _ = b - a - _; ring]
  field_simp [h₀, Δ₀]
  ring

theorem secondInputRecoveredParameter_atParent (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    secondInputRecoveredParameter (secondInputParent r hr hr') = r := by
  have hpos := secondInputDilation_pos r hr
  have h₀ : 1 + secondInputDilation r hr ≠ 0 := by linarith
  unfold secondInputRecoveredParameter
  rw [oneNodeNormalizedScale_secondParent r hr hr']
  rw [show (1 - 1 / (1 + secondInputDilation r hr)) / (1 / (1 + secondInputDilation r hr)) =
    secondInputDilation r hr by field_simp [h₀]; ring, secondInputDilation_eq_linear]
  unfold secondInputDilationLinear
  field_simp [show 1 + oneNodeCayleyGap ≠ 0 by linarith [oneNodeCayleyGap_pos]]

/-- Recover the given normalized quadrilateral from the second positive family. -/
theorem secondInputParent_recover (d : NormalizedDomain 3)
    (hlim : secondInputRecoveredParameter d < 1 / 2) :
    secondInputParent (secondInputRecoveredParameter d) (secondInputRecoveredParameter_pos d) hlim = d := by
  let r := secondInputRecoveredParameter d
  let hr := secondInputRecoveredParameter_pos d
  let e := secondInputParent r hr hlim
  have h₁ : oneNodeNormalizedScale e = oneNodeNormalizedScale d := by
    change oneNodeNormalizedScale (secondInputParent r hr hlim) = _
    rw [oneNodeNormalizedScale_secondParent r hr hlim, secondInputDilation_eq_linear,
      secondInputDilationLinear_recovered]
    field_simp [(oneNodeNormalizedScale_pos d).ne']
    ring
  have hc : boundaryCayleyCoordinate (e.val.angle 2) = boundaryCayleyCoordinate (d.val.angle 2) := by
    have h := (quadrilateralCayleyStep_eq e).trans ((congrArg (fun s : ℝ ↦ s * oneNodeCayleyGap) h₁).trans
      (quadrilateralCayleyStep_eq d).symm)
    unfold quadrilateralCayleyStep at h
    linarith
  have he : e.val.angle 2 = d.val.angle 2 :=
    strictMonoOn_boundaryCayleyCoordinate.injOn (normalized_angle_two_mem e) (normalized_angle_two_mem d) hc
  apply Subtype.ext
  have hAngles : e.val.angle = d.val.angle := by
    funext i
    fin_cases i
    · exact e.property.1.trans d.property.1.symm
    · exact (e.property.2.2 1 rfl).trans (d.property.2.2 1 rfl).symm
    · exact he
    · exact e.property.2.1.trans d.property.2.1.symm
  generalize e.val = E at hAngles ⊢
  generalize d.val = D at hAngles ⊢
  cases E
  cases D
  cases hAngles
  rfl

theorem quadrilateralCayleyCenter_second (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 4) :
    quadrilateralCayleyCenter (secondInputParent r hr hr') i = secondParentCayleyCenter (secondInputDilation r hr) i := by
  let s := secondInputDilation r hr
  fin_cases i
  · rfl
  · rfl
  · change a + quadrilateralCayleyStep (secondInputParent r hr hr') = (b + s * a) / (1 + s)
    rw [quadrilateralCayleyStep_eq, oneNodeNormalizedScale_secondParent]
    change a + 1 / (1 + s) * (b - a) = _
    have hp : 1 + s ≠ 0 := by linarith [secondInputDilation_pos r hr]
    field_simp [hp]
    ring
  · rfl

/-- Positive distance beyond the entire true sewing chart and within the chart geometry bounds. -/
def secondInputOuterParameter : ℝ := min (1 / 2) ((1 + oneNodeCayleyGap) / 32)

theorem secondInputInnerRadius_lt_outer : (1 / 32 : ℝ) < secondInputOuterParameter := by
  change 1 / 32 < min (1 / 2) ((1 + oneNodeCayleyGap) / 32)
  exact lt_min (by norm_num) (by linarith [oneNodeCayleyGap_pos])

theorem secondInputOuterParameter_le_half : secondInputOuterParameter ≤ 1 / 2 := min_le_left _ _

theorem secondInputSewingRadius_lt_inner (u : SewingParameters 1 0) :
    secondInputSewingRadius u < 1 / 32 := by
  have h := oneNodeScale_lt (u.1 0)
  change oneNodeScale (u.1 0) / 8 < _
  linarith

theorem secondInputDilation_lt_of_outer {r : ℝ} (hr : 0 < r) (h : r < secondInputOuterParameter) :
    secondInputDilation r hr < 1 / 16 := by
  have hR := h.trans_le (min_le_right (1 / 2) ((1 + oneNodeCayleyGap) / 32))
  rw [secondInputDilation_eq_linear, secondInputDilationLinear, div_lt_iff₀
    (show 0 < 1 + oneNodeCayleyGap by linarith [oneNodeCayleyGap_pos])]
  linarith

theorem quadrilateralOuterSewingIntervals_disjoint (d : NormalizedDomain 3)
    (h₁ : oneNodeNormalizedScale d < 1 / 3) :
    ¬ secondInputRecoveredParameter d < secondInputOuterParameter := by
  intro h₂
  have hs := secondInputDilation_lt_of_outer (secondInputRecoveredParameter_pos d) h₂
  rw [secondInputDilation_eq_linear, secondInputDilationLinear_recovered,
    div_lt_iff₀ (oneNodeNormalizedScale_pos d)] at hs
  linarith

end CommonOutputSewing
end JainFirst.NativeInterface.V2

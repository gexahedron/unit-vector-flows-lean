module

public import JainFirst.NativeInterface.V2.CommonOutputSewingNeck
public import JainFirst.NativeInterface.V2.CommonOutputSewingSurface
import all JainFirst.NativeInterface.V2.CommonOutputSewing
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeWideCollars

/-!
# The two regions of the common-output second-input sewing

The two collars are measured in the distinct fixed root and child Cayley
coordinates. The relative map multiplies the centered modulus by its actual
positive dilation. These regions cover the normalized parent for small scale.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer

/-- The actual two component gauges into the normalized second-input parent. -/
def secondInputComponentGauge (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) : Fin 2 → DiscAutomorphism :=
  Fin.cases (secondInputRootGauge r hr hr') (fun _ ↦ secondInputChildGauge r hr hr')

/-- The root region away from the child mark cluster. -/
def secondInputRootRegion (r : ℝ) (hr : 0 < r) : Set ℂ :=
  {z | z ∈ normalizedTriangle.surface ∧
    2 * oneNodeCayleyGap * secondInputDilation r hr < ‖oneNodeSecondRootCoordinate z‖}

/-- The child region before the common normalization, measured in its fixed coordinate. -/
def secondInputChildRegion (r : ℝ) (hr : 0 < r) : Set ℂ :=
  {z | z ∈ normalizedTriangle.surface ∧
    secondInputDilation r hr * ‖oneNodeRootCoordinate z‖ < oneNodeCayleyGap / 8}

/-- The exact positive region of either component. -/
def secondInputComponentRegion (r : ℝ) (hr : 0 < r) : Fin 2 → Set ℂ :=
  Fin.cases (secondInputRootRegion r hr) (fun _ ↦ secondInputChildRegion r hr)

/-- Positive sewing parameters give an actual second-input scale inside the collar. -/
def secondInputSewingRadius (u : SewingParameters 1 0) : ℝ := oneNodeScale (u.1 0) / 8

theorem secondInputSewingRadius_pos (u : SewingParameters 1 0) (hu : SewingPositive u) :
    0 < secondInputSewingRadius u :=
  div_pos (scaleAt_pos hu) (by norm_num)

theorem secondInputSewingRadius_lt (u : SewingParameters 1 0) : secondInputSewingRadius u < 1 / 2 := by
  unfold secondInputSewingRadius
  linarith [oneNodeScale_lt (u.1 0)]

theorem secondInputSewingRadius_dilation (u : SewingParameters 1 0) (hu : SewingPositive u) :
    secondInputDilation (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu) < 1 / 16 := by
  calc
    _ ≤ 2 * secondInputSewingRadius u := secondInputDilation_le_two_mul _ _
    _ < 1 / 16 := by
      unfold secondInputSewingRadius
      linarith [oneNodeScale_lt (u.1 0)]

theorem secondInputSewingRadius_contDiff : ContDiff ℝ ∞ secondInputSewingRadius :=
  contDiff_scaleAt.div_const 8

theorem secondInputSewingRadius_zero {u : SewingParameters 1 0} (hu : SewingNodal u) :
    secondInputSewingRadius u = 0 := by
  have h := scaleAt_zero hu
  change oneNodeScale (u.1 0) = 0 at h
  simp [secondInputSewingRadius, h]

/-- The relative gauge transports the modulus with its actual positive dilation. -/
theorem secondInputRelativeGauge_norm (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    {z : ℂ} (hz : z ∈ closedDisc) (h1 : z ≠ 1) :
    ‖oneNodeSecondRootCoordinate
      ((secondInputRootGauge r hr hr').invFun ((secondInputChildGauge r hr hr').toFun z))‖ =
      secondInputDilation r hr * ‖oneNodeRootCoordinate z‖ := by
  have h := secondInputRelativeGauge_matches_neckGauge r hr hr' hz
  change (secondInputRootGauge r hr hr').invFun ((secondInputChildGauge r hr hr').toFun z) =
    (oneNodeSecondNeckGauge (secondInputDilation r hr) (secondInputDilation_pos r hr)).toFun z at h
  rw [h, oneNodeSecondNeckGauge_offset _ _ hz h1, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (secondInputDilation_pos r hr)]

private theorem input_two_firstOffset : ‖oneNodeRootCoordinate (normalizedTriangle.puncture 2)‖ =
    oneNodeCayleyGap := by
  change ‖realOffset (normalizedTriangle.puncture 2)‖ = b - a
  rw [triangle_puncture_2, norm_realOffset_realCayley, abs_of_pos (sub_pos.mpr a_lt_b)]

private theorem input_one_secondOffset : ‖oneNodeSecondRootCoordinate (normalizedTriangle.puncture 1)‖ =
    oneNodeCayleyGap := by
  have hzero : oneNodeRootCoordinate (normalizedTriangle.puncture 1) = 0 := by
    unfold oneNodeRootCoordinate realOffset
    rw [triangle_puncture_1, realCayley, inverseCayley_cayley (by simp), sub_self]
  rw [oneNodeSecondRootCoordinate_apply, hzero, zero_sub, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_pos oneNodeCayleyGap_pos]

private theorem triangleMark_closed (i : Fin 3) : normalizedTriangle.puncture i ∈ closedDisc :=
  sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary i)

private theorem triangleInputTwo_ne_one : normalizedTriangle.puncture 2 ≠ 1 := by
  intro h
  exact (by decide : (2 : Fin 3) ≠ 0) (V4.polygonDomain_puncture_injective normalizedTriangle (h.trans triangle_puncture_0.symm))

theorem secondInputRoot_mapsTo_parent_surface (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    MapsTo (secondInputRootGauge r hr hr').toFun (secondInputRootRegion r hr)
      (secondInputParent r hr hr').val.surface := by
  let R := secondInputRootGauge r hr hr'
  let C := secondInputChildGauge r hr hr'
  let P := (secondInputParent r hr hr').val
  intro z hz
  have hzT : z ∈ normalizedTriangle.surface := hz.1
  have hcut : 2 * oneNodeCayleyGap * secondInputDilation r hr < ‖oneNodeSecondRootCoordinate z‖ := hz.2
  refine ⟨R.mapsTo_closed hzT.1, ?_⟩
  rintro ⟨i, hi⟩
  have avoid (j : Fin 3) (h : R.toFun (normalizedTriangle.puncture j) = R.toFun z) : False :=
    hzT.2 ⟨j, R.inverse.1.injOn (triangleMark_closed j) hzT.1 h⟩
  have his : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases his with rfl | rfl | rfl | rfl
  · exact avoid 0 ((secondInputRootGauge_output r hr hr').trans hi)
  · exact avoid 1 ((secondInputRootGauge_input r hr hr').trans hi)
  · exact avoid 2 ((secondInputRootGauge_node r hr hr').trans hi)
  · have h := secondInputChildGauge_input r hr hr' (1 : Fin 2)
    change C.toFun (normalizedTriangle.puncture 2) = P.puncture 3 at h
    have he : R.invFun (C.toFun (normalizedTriangle.puncture 2)) = z := by
      rw [h.trans hi, R.inverse.1 hzT.1]
    have hn := secondInputRelativeGauge_norm r hr hr' (triangleMark_closed 2) triangleInputTwo_ne_one
    change ‖oneNodeSecondRootCoordinate (R.invFun (C.toFun (normalizedTriangle.puncture 2)))‖ = _ at hn
    rw [he, input_two_firstOffset] at hn
    linarith [mul_pos (secondInputDilation_pos r hr) oneNodeCayleyGap_pos]

theorem secondInputChild_mapsTo_parent_surface (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    MapsTo (secondInputChildGauge r hr hr').toFun (secondInputChildRegion r hr)
      (secondInputParent r hr hr').val.surface := by
  let R := secondInputRootGauge r hr hr'
  let C := secondInputChildGauge r hr hr'
  let P := (secondInputParent r hr hr').val
  intro z hz
  have hzT : z ∈ normalizedTriangle.surface := hz.1
  have hcut : secondInputDilation r hr * ‖oneNodeRootCoordinate z‖ < oneNodeCayleyGap / 8 := hz.2
  refine ⟨C.mapsTo_closed hzT.1, ?_⟩
  rintro ⟨i, hi⟩
  have avoid (j : Fin 3) (h : C.toFun (normalizedTriangle.puncture j) = C.toFun z) : False :=
    hzT.2 ⟨j, C.inverse.1.injOn (triangleMark_closed j) hzT.1 h⟩
  have his : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases his with rfl | rfl | rfl | rfl
  · exact avoid 0 ((secondInputChildGauge_output r hr hr').trans hi)
  · have he : R.invFun (C.toFun z) = normalizedTriangle.puncture 1 := by
      rw [← hi, ← secondInputRootGauge_input r hr hr', R.inverse.1 (triangleMark_closed 1)]
    have hn := secondInputRelativeGauge_norm r hr hr' hzT.1 (contour_ne_one hzT)
    change ‖oneNodeSecondRootCoordinate (R.invFun (C.toFun z))‖ = _ at hn
    rw [he, input_one_secondOffset] at hn
    linarith [oneNodeCayleyGap_pos]
  · have h := secondInputChildGauge_input r hr hr' (0 : Fin 2)
    change C.toFun (normalizedTriangle.puncture 1) = P.puncture 2 at h
    exact avoid 1 (h.trans hi)
  · have h := secondInputChildGauge_input r hr hr' (1 : Fin 2)
    change C.toFun (normalizedTriangle.puncture 2) = P.puncture 3 at h
    exact avoid 2 (h.trans hi)

theorem secondInputComponent_mapsTo_parent_surface (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (i : Fin 2) :
    MapsTo (secondInputComponentGauge r hr hr' i).toFun (secondInputComponentRegion r hr i)
      (secondInputParent r hr hr').val.surface := by
  fin_cases i
  · exact secondInputRoot_mapsTo_parent_surface r hr hr'
  · exact secondInputChild_mapsTo_parent_surface r hr hr'

/-- For small dilation the two exact regions cover the normalized punctured parent. -/
theorem secondInputComponentRegions_cover (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) :
    (secondInputParent r hr hr').val.surface =
      (secondInputRootGauge r hr hr').toFun '' secondInputRootRegion r hr ∪
      (secondInputChildGauge r hr hr').toFun '' secondInputChildRegion r hr := by
  ext z
  constructor
  · intro hz
    let R := secondInputRootGauge r hr hr'
    let C := secondInputChildGauge r hr hr'
    let x := R.invFun z
    let y := C.invFun z
    have hx := secondInputRootGauge_inv_mapsTo_surface r hr hr' hz
    have hy := secondInputChildGauge_inv_mapsTo_surface r hr hr' hz
    have hR : R.toFun x = z := R.inverse.2 hz.1
    have hC : C.toFun y = z := C.inverse.2 hz.1
    by_cases h : 2 * oneNodeCayleyGap * secondInputDilation r hr < ‖oneNodeSecondRootCoordinate x‖
    · exact Or.inl ⟨x, ⟨hx, h⟩, hR⟩
    · have he := secondInputRelativeGauge_norm r hr hr' hy.1 (contour_ne_one hy)
      change ‖oneNodeSecondRootCoordinate (R.invFun (C.toFun y))‖ =
        secondInputDilation r hr * ‖oneNodeRootCoordinate y‖ at he
      rw [hC] at he
      have hsmall := mul_lt_mul_of_pos_left hs (mul_pos two_pos oneNodeCayleyGap_pos)
      refine Or.inr ⟨y, ⟨hy, ?_⟩, hC⟩
      change ‖oneNodeSecondRootCoordinate x‖ = _ at he
      rw [← he]
      exact (le_of_not_gt h).trans_lt (by linarith)
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact secondInputRoot_mapsTo_parent_surface r hr hr' hw
    · exact secondInputChild_mapsTo_parent_surface r hr hr' hw

end JainFirst.NativeInterface.V2.CommonOutputSewing

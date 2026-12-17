module

public import JainFirst.NativeInterface.V2.CommonOutputSewing
import all JainFirst.NativeInterface.V2.CommonOutputSewing
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon

/-!
# Marked surface maps for the common-output second sewing
-/

open Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

theorem secondInputDilation_le_two_mul (r : ℝ) (hr : 0 < r) :
    secondInputDilation r hr ≤ 2 * r := by
  have hGap : nextGap normalizedTriangle (1 : Fin 2) = 1 := rfl
  have hWidth := width_nonneg normalizedTriangle childArity
  change (2 * r) * nextGap normalizedTriangle (1 : Fin 2) /
    (nextGap normalizedTriangle (1 : Fin 2) + width normalizedTriangle childArity) ≤ 2 * r
  rw [hGap, mul_one]
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith [mul_nonneg hr.le hWidth]

theorem secondInputRootGauge_output (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    (secondInputRootGauge r hr hr').toFun (normalizedTriangle.puncture 0) =
      (secondInputParent r hr hr').val.puncture 0 := by
  let D := rawSecondInputParent r hr hr'
  have hD : D.puncture 0 = 1 := mergedDomain_output _ _ _ _ _ _ _
  change (stableNormalizer (by decide : 2 ≤ 3) D).toFun
    ((outputFrame normalizedTriangle).toFun (normalizedTriangle.puncture 0)) = _
  rw [outputFrame_output, ← hD]
  exact stableNormalizer_puncture _ _ _

theorem secondInputChildGauge_output (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    (secondInputChildGauge r hr hr').toFun (normalizedTriangle.puncture 0) =
      (secondInputParent r hr hr').val.puncture 0 := by
  let D := rawSecondInputParent r hr hr'
  have hD : D.puncture 0 = 1 := mergedDomain_output _ _ _ _ _ _ _
  change (stableNormalizer (by decide : 2 ≤ 3) D).toFun
    ((childGauge normalizedTriangle normalizedTriangle (1 : Fin 2) childArity r hr).toFun
      (normalizedTriangle.puncture 0)) = _
  rw [childGauge_output, ← hD]
  exact stableNormalizer_puncture _ _ _

/-- Each root marking is one of the actual parent markings. -/
theorem secondInputRootGauge_marks (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 3) :
    (secondInputRootGauge r hr hr').toFun (normalizedTriangle.puncture i) =
      (secondInputParent r hr hr').val.puncture ((![0,1,2] : Fin 3 → Fin 4) i) := by
  fin_cases i
  · exact secondInputRootGauge_output r hr hr'
  · exact secondInputRootGauge_input r hr hr'
  · exact secondInputRootGauge_node r hr hr'

/-- Each child marking is one of the actual parent markings. -/
theorem secondInputChildGauge_marks (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 3) :
    (secondInputChildGauge r hr hr').toFun (normalizedTriangle.puncture i) =
      (secondInputParent r hr hr').val.puncture ((![0,2,3] : Fin 3 → Fin 4) i) := by
  fin_cases i
  · exact secondInputChildGauge_output r hr hr'
  · exact secondInputChildGauge_input r hr hr' (0 : Fin 2)
  · exact secondInputChildGauge_input r hr hr' (1 : Fin 2)

private theorem inv_mapsTo_surface_of_marks {n m : ℕ} (d : Domain n) (e : Domain m)
    (g : DiscAutomorphism) (ι : Fin (n + 1) → Fin (m + 1))
    (hmarks : ∀ i, g.toFun (d.puncture i) = e.puncture (ι i)) :
    MapsTo g.invFun e.surface d.surface := by
  intro z hz
  refine ⟨g.mapsTo_closed_inv hz.1, ?_⟩
  rintro ⟨i, hi⟩
  have hEq := congrArg g.toFun hi
  rw [g.inverse.2 hz.1, hmarks] at hEq
  exact hz.2 ⟨ι i, hEq⟩

theorem secondInputRootGauge_inv_mapsTo_surface (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    MapsTo (secondInputRootGauge r hr hr').invFun
      (secondInputParent r hr hr').val.surface normalizedTriangle.surface :=
  inv_mapsTo_surface_of_marks _ _ _ ![0,1,2] (secondInputRootGauge_marks r hr hr')

theorem secondInputChildGauge_inv_mapsTo_surface (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    MapsTo (secondInputChildGauge r hr hr').invFun
      (secondInputParent r hr hr').val.surface normalizedTriangle.surface :=
  inv_mapsTo_surface_of_marks _ _ _ ![0,2,3] (secondInputChildGauge_marks r hr hr')

end JainFirst.NativeInterface.V2.CommonOutputSewing


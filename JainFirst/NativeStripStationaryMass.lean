module

public import JainFirst.ChordFlowConcentrationDensity
public import JainFirst.Native.GluingConstantStrip
import all JainFirst.Floer.Strip

/-! # Pointwise native geometric mass of a stationary Hamiltonian strip -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M] {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- Stationarity makes the actual pulled strip constant, so the physical
geometric density is identically zero, including its zero extension. -/
theorem hamiltonianStrip_complexDensity_eq_zero_of_stationary
    (hω : form.IsSymplectic) (u : Strip P input output) (hu : ¬u.Nonstationary) :
    u.complexDensity = 0 := by
  let D := chordFlowStraightenedData P hω
  let v := chordFlowStraightenedStrip hω u
  have hv : ¬v.Nonstationary := fun h ↦ hu ((chordFlowStraightenedStrip_nonstationary_iff hω u).1 h)
  have hD : ∀ t x, D.hamiltonian (t, x) = 0 := fun _ _ ↦ rfl
  have hmap := Native.Gluing.stationary_strip_map D hD v hv
  have hreal : stripMap v.map = fun _ : ℝ × ℝ ↦ (chordFlowStraightenedChord hω output).val chordStart := by
    funext z
    unfold stripMap
    rw [hmap]
    rfl
  rw [← chordFlowStraightenedStrip_complexDensity hω u]
  funext z
  by_cases hz : z ∈ Complex.equivRealProdCLM ⁻¹' openStrip
  · rw [Strip.complexDensity, indicator_of_mem hz]
    have heq := v.density_eq_tame_square (show Complex.equivRealProdCLM z ∈ openStrip from hz)
    change stripDensity D v.map (Complex.equivRealProdCLM z) = _
    rw [heq, hreal, mfderiv_const]
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  · rw [Strip.complexDensity, indicator_of_notMem hz]
    rfl

end JainFirst.Floer.V4

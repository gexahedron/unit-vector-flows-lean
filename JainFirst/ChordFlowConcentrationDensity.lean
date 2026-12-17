module

public import JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
public import JainFirst.StripBubbleAccounting
public import JainFirst.StripBubble2Native
public import JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.StripBubble2Native

/-!
# Actual strip density in the straightened concentration coordinates

Untwisting the native Hamiltonian preserves the geometric energy pointwise on
the open strip. The two complex-density functions also agree on both boundary
lines and off the strip, where both extensions are zero.
-/

public noncomputable section

open Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} (hform : form.IsSymplectic) {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)

/-- Straightening preserves each original complex strip mass, including the
zero extension used by the native footprint integrals. -/
theorem chordFlowStraightenedStrip_complexDensity :
    (chordFlowStraightenedStrip hform u).complexDensity = u.complexDensity := by
  funext z
  by_cases hz : Complex.equivRealProdCLM z ∈ openStrip
  · have hpre : z ∈ Complex.equivRealProdCLM ⁻¹' openStrip := hz
    rw [Strip.complexDensity, Strip.complexDensity, indicator_of_mem hpre, indicator_of_mem hpre]
    change stripDensity (chordFlowStraightenedData P hform)
      (chordFlowStraightenedMap hform.isNondegenerate u) (Complex.equivRealProdCLM z) =
        stripDensity P u.map (Complex.equivRealProdCLM z)
    rw [stripDensity, chordFlowStraightenedData_timeDerivative]
    exact chordFlowStraightenedMap_density P hform u hz
  · simp only [Strip.complexDensity, mem_preimage, hz, not_false_eq_true, indicator_of_notMem]

/-- Straightening preserves the native strip energy with its original normalization. -/
theorem chordFlowStraightenedStrip_energy :
    (chordFlowStraightenedStrip hform u).energy = u.energy := by
  rw [← (chordFlowStraightenedStrip hform u).integral_complexDensity,
    chordFlowStraightenedStrip_complexDensity hform u, u.integral_complexDensity]

/-- At every point of the actual closed source, the forward time map recovers
exactly the original native complex-coordinate strip. -/
theorem chordFlowStraightenedStrip_complexMap_recover {z : ℂ}
    (hz : z ∈ StripCompactness.complexStrip) :
    chordFlow P 0 z.im ((chordFlowStraightenedStrip hform u).complexMap z) = u.complexMap z := by
  change chordFlow P 0 z.im
    (stripMap (chordFlowStraightenedMap hform.isNondegenerate u) (Complex.equivRealProdCLM z)) = _
  rw [stripMap_chordFlowStraightenedMap hform.isNondegenerate u
      (show Complex.equivRealProdCLM z ∈ closedStrip from hz),
    chordFlow_trans P hform.isNondegenerate,
    show (Complex.equivRealProdCLM z).2 = z.im from rfl, chordFlow_self]
  rfl

end JainFirst.Floer.V4

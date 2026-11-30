module

public import TauCeti.Geometry.Manifold.Morse.Sphere.Boundary
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
import all Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# One shared actual circle atlas for the Clifford geometry

These declarations expose the existing Mathlib circle atlas through its opaque
unit-sphere abbreviation. The actual sphere atlas is retained. The Clifford flow,
product field and critical-generator proofs install these same declarations
locally, so their tangent fields and cells use literally the same chart data.
No new native brane presentation or analytic carrier is introduced.
-/

public noncomputable section

open Metric TauCeti
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

/-- AD08, adaptation. The actual complex unit circle has real ambient dimension two. -/
theorem cliffordCircleFinrankFact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨by norm_num [Complex.finrank_real_complex]⟩

attribute [local instance] cliffordCircleFinrankFact

/-- AD08, adaptation. The actual Mathlib circle chart dictionary, exposed unchanged
through its unit-sphere abbreviation for common use by every local Clifford model. -/
@[expose, instance_reducible] def cliffordCircleCharts :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle

attribute [local instance] cliffordCircleCharts

/-- AD08, adaptation. The same actual circle atlas is smooth, from its existing
analytic manifold structure. No unrelated circle model is selected. -/
theorem cliffordCircleManifold : IsManifold (𝓡 1) ∞ Circle := by
  have : IsManifold (𝓡 1) ω Circle := inferInstance
  exact IsManifold.of_le (n := ω) le_top

end JainFirst.PaperFaithful.Pearl2

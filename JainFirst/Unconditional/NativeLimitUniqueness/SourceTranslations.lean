module

public import JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslationCore
public import JainFirst.NativeInterface.V2.UnaryStripRealizationGeometry
import all JainFirst.NativeInterface.V2.UnaryStripRealizationGeometry
import all JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore

/-!
# Transport between lifts of the same original native moduli sequence

Equality of native unary moduli points gives literal real translations of
their physical strip maps. The supplied profile centres are shifted by
exactly these translations. Full endpoints, geometric energy, separation
parameters and the order of the broken components stay the original ones.
No invariance of arbitrary full-building convergence is postulated.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.UnaryStrip NativeInterface.V2 StripCompactness
  Gluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

section Native

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {a b : O} {input output : D.Generators a b}

/-- Two original configuration lifts of the same native moduli sequence
differ physically by actual longitudinal translations at every index.
These are source-coordinate translations only, with the original full chord
fibre and datum fixed. -/
theorem exists_source_shifts_of_moduliPoint_eq
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (u u' : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output)
    (hpoint : ∀ n, moduliPoint D ![a,b] (unaryInputs D a b input) output (u n) =
      moduliPoint D ![a,b] (unaryInputs D a b input) output (u' n)) :
    ∃ t : ℕ → ℝ, ∀ n,
      (unaryConfigurationStrip D a b input output hData (u' n)).val.map =
        ((unaryConfigurationStrip D a b input output hData (u n)).val.longitudinalShift (t n)).map := by
  classical
  have H (n : ℕ) : ∃ t : ℝ,
      (unaryConfigurationStrip D a b input output hData (u' n)).val.map =
        ((unaryConfigurationStrip D a b input output hData (u n)).val.longitudinalShift t).map := by
    have hQ : stripPoint (D.pairData a b) input output
        (unaryConfigurationStrip D a b input output hData (u' n)) =
      stripPoint (D.pairData a b) input output
        (unaryConfigurationStrip D a b input output hData (u n)) := by
      change unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb
          (moduliPoint D ![a,b] (unaryInputs D a b input) output (u' n)) =
        unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb
          (moduliPoint D ![a,b] (unaryInputs D a b input) output (u n))
      exact congrArg (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb)
        (hpoint n).symm
    obtain ⟨t,ht⟩ := Quotient.exact hQ
    refine ⟨t,?_⟩
    rw [Strip.longitudinalShift_map]
    apply compactStripMap_ext
    intro s τ
    rw [compactStripShift_finite]
    exact ht s τ
  choose t ht using H
  exact ⟨t,ht⟩

end Native

end JainFirst.Unconditional.NativeLimitUniqueness

module

public import JainFirst.Floer.NativeStripC0Smooth
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.NativeInterface.V2.Application

/-!
# All physical jets for an actual ordinary graph stage

The generic native C0-to-smooth theorem applies to each literal ordinary
graph-stage datum `P`. Its ambient metric is the finite product round
metric, its lower support is the original graph vertex constraint, and its
upper support is the actual mixture of antidiagonal spheres and equators.
The existing graph and stage branes supply every geometric hypothesis.

No validity certificate, pair nondegeneracy, energy bound or gradient bound
is supplied by the caller. The only convergence premise is value
convergence of the given native strip sequence. The conclusion retains
that entire sequence, the fixed original datum, and both closed edges.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "formS" => sphereProductForm D
local notation "sympS" => sphereProductForm_isSymplectic D
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "C" s => nativeStageBrane s

include φ

/-- For the actual ordinary stage, original complex-coordinate C0
convergence implies all-order physical chart convergence up to both
boundary lines. The actual compact brane presentations are constructed. -/
theorem nativeStageStrip_smooth_complex_convergence_of_locallyUniformly
    {P : StripData formS} {s : Finset E}
    {input output input' output' : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    (u : ℕ → Strip P input output) (v : Strip P input' output')
    (hPhysical : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      v.complexMap atTop complexStrip) :
    ∀ x : D → UnitSphere, ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt Iₛ x ∘ (u n).complexMap) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt Iₛ x ∘ v.complexMap) complexStrip)
      atTop (complexStrip ∩ v.complexMap ⁻¹' (extChartAt Iₛ x).source) := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := by dsimp [graphBranes]; infer_instance
  let : IsManifold (B).model ∞ (B).carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (C s).model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace (C s).carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold (C s).model ∞ (C s).carrier := (nativeStageBrane_valid s).1
  exact nativeStrip_smooth_complex_convergence_of_locallyUniformly sympS
    (sphereProductInclusion_isometry D) (sphereProductInclusion_isImmersion D)
    (graphBranes_valid G φ Floer.V2.Label.vertex).2.1 (nativeStageBrane_valid s).2.1
    (range_vertexBraneParam G φ).symm (range_nativeStageParam s).symm u v hPhysical

/-- On every compact real-coordinate chart window of a literal ordinary
stage, C0 convergence of the supplied original native strips gives
uniform convergence of all their physical spatial derivatives. -/
theorem nativeStageStrip_smooth_convergence_of_locallyUniformly
    {P : StripData formS} {s : Finset E}
    {input output input' output' : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    (u : ℕ → Strip P input output) (v : Strip P input' output')
    (hPhysical : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map)
      (stripMap v.map) atTop closedStrip) :
    ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ closedStrip ∩ (stripMap v.map) ⁻¹' (extChartAt Iₛ x).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt Iₛ x ∘ stripMap (u n).map) closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt Iₛ x ∘ stripMap v.map) closedStrip)
        atTop K := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := by dsimp [graphBranes]; infer_instance
  let : IsManifold (B).model ∞ (B).carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (C s).model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace (C s).carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold (C s).model ∞ (C s).carrier := (nativeStageBrane_valid s).1
  exact nativeStrip_smooth_convergence_of_locallyUniformly sympS
    (sphereProductInclusion_isometry D) (sphereProductInclusion_isImmersion D)
    (graphBranes_valid G φ Floer.V2.Label.vertex).2.1 (nativeStageBrane_valid s).2.1
    (range_vertexBraneParam G φ).symm (range_nativeStageParam s).symm u v hPhysical

end JainFirst.Floer.V4

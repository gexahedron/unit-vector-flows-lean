module

public import JainFirst.Floer.NativePhysicalDiscCapWitness
public import JainFirst.Pairwise.NativeGraphSelectedBreakWeights
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.RelativeEvaluationCore

/-!
# The exact labelled coefficient of an actual selected boundary bubble patch

A chosen literal intermediate graph stage supplies the actual Lagrangian
label of either physical boundary. Reading the relative class of the
concrete filled patch on that label gives exactly the extracted disc's
native Laurent monomial. It does not assert a global strip-class splitting
through the exterior of the patch, nor a gluing collar.
-/

public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "formS" => sphereProductForm D
local notation "sympS" => sphereProductForm_isSymplectic D
local notation "inclS" => sphereProductInclusion D
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "C" s => nativeStageBrane s

private def capStageBrane (s : Finset E) (upper : Bool) :
    BraneData (sphereProductModel D) (Ambient E) := Bool.rec (B) (C s) upper

private theorem capStageBrane_geometry (s : Finset E) (upper : Bool) :
    let br := capStageBrane G φ s upper
    br.Valid (sympS).isNondegenerate ∧ br.model.Boundaryless ∧ CompactSpace br.carrier ∧
      (if upper then edgeStage s else G.vertexConstraint) = range br.embedding := by
  cases upper
  · exact ⟨Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex,
      graphBrane_model_boundaryless G φ Floer.V2.Label.vertex,
      compact_graphBrane_carrier G φ Floer.V2.Label.vertex, (range_vertexBraneParam G φ).symm⟩
  · have hb : (nativeStageModel s).Boundaryless := inferInstance
    have hc : CompactSpace (NativeStageCarrier s) := inferInstance
    exact ⟨nativeStageBrane_valid s, hb, hc, (range_nativeStageParam s).symm⟩

/-- Insert the actual disc relative class on exactly its selected graph
boundary label, which is not identified with the opposite label. -/
def stageBoundaryDiscClass (s : Finset E) (upper : Bool)
    (x : DiscClass (if upper then edgeStage s else G.vertexConstraint)) :
    PolygonClass (TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage s)) := by
  have h : (if upper then edgeStage s else G.vertexConstraint) =
      stripLabels G.vertexConstraint (edgeStage s) upper := by cases upper <;> rfl
  exact PolygonClass.disc (X := TopCat.of (Ambient E)) (stripLabels G.vertexConstraint (edgeStage s))
    upper (cast (congrArg (fun L : Set (Ambient E) ↦ DiscClass L) h) x)

/-- On the exact first-bubble subsequence, a concrete cap of a literal affine
patch contributes precisely the true disc monomial, for arbitrary coefficient
units. This is the local contribution only; no class of a smoothed strip
is inferred from it. -/
theorem actualStage_firstBoundaryDiscCap_unitMonomial
    {P : StripData formS} {s : Finset E}
    {input output : HamiltonianChord P G.vertexConstraint (edgeStage s)}
    {u : ℕ → Strip P input output} {upper : Bool} {z₀ : ℂ} {A : ℝ}
    (b : PhysicalFirstBubbleWitness u inclS upper z₀ A)
    (d : HolomorphicDisc (sphereProductModel D) (if upper then edgeStage s else G.vertexConstraint)
      (P.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : b.component = .inr d) :
    ∃ r > (0 : ℝ), ∃ R > r, ∀ᶠ n in atTop,
      ∃ f : LabelledContinuousDisc (if upper then edgeStage s else G.vertexConstraint),
        (∀ z : ℂ, ∀ hz : z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          f.map (boundaryScaleCayley z hz) =
            (u (b.sub n)).complexMap (b.component.chart upper (b.center n) (b.scale n) z)) ∧
        (∀ w ∈ boundaryScaleExterior R, f.map w = d.val 1) ∧
        f.relClass = d.val.relClass ∧
        ∀ {K : Type} [CommMonoid K] (x : E → Kˣ),
          (∏ e, x e ^ stageExponent G φ s (stageBoundaryDiscClass G s upper f.relClass) e) =
            ∏ e, x e ^ stageExponent G φ s (stageBoundaryDiscClass G s upper d.val.relClass) e := by
  let br := capStageBrane G φ s upper
  obtain ⟨hValid, hBdy, hCompact, hLabel⟩ := capStageBrane_geometry G φ s upper
  let : br.model.Boundaryless := hBdy
  let : CompactSpace br.carrier := hCompact
  let : IsManifold br.model ∞ br.carrier := hValid.1
  obtain ⟨r, hr, R, hrr, hC⟩ := b.exists_eventually_boundaryScale_discClass
    (IN := br.model) (j := br.embedding) sympS hValid.2.1 hLabel (sphereProductInclusion_isometry D) d hd
  refine ⟨r, hr, R, hrr, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨f, hI, hO, hClass⟩ := hn
  refine ⟨f, hI, hO, hClass, fun {K} _ x ↦ ?_⟩
  exact congrArg (fun c ↦ ∏ e, x e ^ stageExponent G φ s (stageBoundaryDiscClass G s upper c) e) hClass

end JainFirst.Pairwise.GraphCoefficients

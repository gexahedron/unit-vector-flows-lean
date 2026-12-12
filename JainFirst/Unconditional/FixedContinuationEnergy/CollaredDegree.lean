module

public import JainFirst.Unconditional.FixedContinuationEnergy.Cylinder
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.ActualClasses
public import JainFirst.Unconditional.ContinuationCollaredMaslov.ClosedDifference

/-! The two given strips may have different interior data. Only the
full endpoint paths and endpoint values of the collar clocks coincide. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open ContinuationCollaredMaslov

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open GraphTrace NativeCylindricalReindex NativeCylindricalGraph
open CylindricalGraphBraneAttachment NativeCylindricalBroken.Characters
open NativeCylindricalSelectedComparison
open JainFirst.Unconditional.CrossBlock
open JainFirst.Unconditional.ContinuationCollaredClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (P : StripData (sphereProductForm (Dart E)))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)
  (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IA" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "LowerFibre" => compactSupport edge (chordFinalLower P G.vertexConstraint)
local notation "Upper" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile LowerFibre) Upper
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "hW" => contDiff_cylindricalTestProfile W.H (W.C + 1)
local notation "ev" => (movingEvaluation G φ edge (chordTimeOneHomeomorph P hω)
  (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s W.outgoingProfile :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] (E → ℤ))

local instance collaredDegreeTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance collaredDegreeTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {K K' : ContinuationData
    (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper lower' upper' : ChordInterval → Set
    (CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))}
  {input output : C(ChordInterval,
    CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))}
  {clock clock' : ChordInterval → ℝ}
  (hclock : Continuous clock) (hclock' : Continuous clock')
  (u : ContinuationStrip K lower upper input output)
  (v : ContinuationStrip K' lower' upper' input output)
  (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c))
      (compactSupport edge (chordFinalLower P G.vertexConstraint)))
  {T : Set (CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))}
  (hUpper : ∀ c, upper c = T)
  (hLower' : ∀ c, lower' c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c))
      (compactSupport edge (chordFinalLower P G.vertexConstraint)))
  (hUpper' : ∀ c, upper' c = T)

local notation "j₀" => lowerEmbedding G φ edge P (profile := W.outgoingProfile) hW
local notation "j₁" => upperEmbedding edge hR s
local notation "Low" => cobordismFixedBoundaryLower W.outgoingProfile LowerFibre

theorem collared_degree
    (hs : clock chordStart = clock' chordStart) (hf : clock chordFinish = clock' chordFinish)
    (ht : T = Upper)
    (C : MixedStageCobordismRelativeSections RD (stripLabels Low T))
    (hC₀ : ∀ x (hx : j₀ x ∈ Low), C.plane false ⟨j₀ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent RD j₀ x)
    (hC₁ : ∀ x (hx : j₁ x ∈ T), C.plane true ⟨j₁ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent RD j₁ x) :
    C.maslov (actualCollaredClosedDifference W hclock hclock' u v LowerFibre T
      hLower hUpper hLower' hUpper' hs hf) =
      2 * ((∑ e : E, ev (actualCollaredClass W hclock u LowerFibre Upper hLower
        (fun c ↦ (hUpper c).trans ht)) e) -
        ∑ e : E, ev (actualCollaredClass W hclock' v LowerFibre Upper hLower'
          (fun c ↦ (hUpper' c).trans ht)) e) := by
  subst T
  rw [cylinder_maslov_degree G φ edge P (profile := W.outgoingProfile) hW hR s C hC₀ hC₁,
    actualCollaredClosedDifference_val,map_sub]
  simp only [Pi.sub_apply,Finset.sum_sub_distrib]

end JainFirst.Unconditional.FixedContinuationEnergy

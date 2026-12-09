module

public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core
public import JainFirst.Unconditional.ContinuationCollaredClass.ClassDifference
public import JainFirst.Unconditional.ContinuationCollaredClass.RelativeClassDifference
public import JainFirst.Floer.SignedSquareRepeatedLabel

/-!
# Original collared and retained capped continuation differences

The full original collared maps retain all sphere coordinates and their
literal planar bands. Their complete ordered ends agree when the original
end chords and the endpoint clock values agree, even with independent
interior continuation data and clocks. This proves closedness of their
actual signed difference and applies the physical area/original-degree
calibration. The accepted retained-cap comparison then gives the same
identity at independent late cuts of those exact cap records.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredAreaDegree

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

local instance actualClassesTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance actualClassesTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "area" => (pairArea RD
  (lowerEmbedding G φ edge P (profile := W.outgoingProfile) hW) (upperEmbedding edge hR s)
  (L₀ := cobordismFixedBoundaryLower W.outgoingProfile LowerFibre) (L₁ := Upper)
  (lowerEmbedding_range G φ edge P (profile := W.outgoingProfile) hW)
  (upperEmbedding_range edge hR s)
  (lowerEmbedding_isLagrangian G φ edge P (profile := W.outgoingProfile) hW)
  (upperEmbedding_isLagrangian edge hR s) :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] ℝ)

section Original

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
  (hUpper : ∀ c, upper c = cobordismFixedBoundaryUpper hR (remainingStage edge s))
  (hLower' : ∀ c, lower' c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c))
      (compactSupport edge (chordFinalLower P G.vertexConstraint)))
  (hUpper' : ∀ c, upper' c = cobordismFixedBoundaryUpper hR (remainingStage edge s))

/-- The area-degree identity holds for the actual unflattened collared
class difference of two original same-end continuations. Only endpoint
clock values agree; the two interior clocks and data remain independent. -/
theorem actualCollaredClass_area_eq_originalDegree_of_endClocks
    (hStart : clock chordStart = clock' chordStart)
    (hFinish : clock chordFinish = clock' chordFinish) :
    area (actualCollaredClass W hclock u LowerFibre Upper hLower hUpper -
      actualCollaredClass W hclock' v LowerFibre Upper hLower' hUpper') =
      (2 * Real.pi) * ((∑ e : E,
        ev (actualCollaredClass W hclock u LowerFibre Upper hLower hUpper -
          actualCollaredClass W hclock' v LowerFibre Upper hLower' hUpper') e : ℤ) : ℝ) := by
  have hOut : ∀ t, actualCollaredSquare W hclock u LowerFibre hLower (0, t) =
      actualCollaredSquare W hclock' v LowerFibre hLower' (0, t) := by
    intro t
    change actualCollaredSquare W hclock u LowerFibre hLower (chordStart, t) =
      actualCollaredSquare W hclock' v LowerFibre hLower' (chordStart, t)
    rw [actualCollaredSquare_output, actualCollaredSquare_output, hStart]
  have hIn : ∀ t, actualCollaredSquare W hclock u LowerFibre hLower (1, t) =
      actualCollaredSquare W hclock' v LowerFibre hLower' (1, t) := by
    intro t
    change actualCollaredSquare W hclock u LowerFibre hLower (chordFinish, t) =
      actualCollaredSquare W hclock' v LowerFibre hLower' (chordFinish, t)
    rw [actualCollaredSquare_input, actualCollaredSquare_input, hFinish]
  have hBoundary : PolygonClass.boundary (X := TopCat.of Target) Labels
      (actualCollaredClass W hclock u LowerFibre Upper hLower hUpper) =
      PolygonClass.boundary (X := TopCat.of Target) Labels
        (actualCollaredClass W hclock' v LowerFibre Upper hLower' hUpper') :=
    signedSquareClass_boundary_eq_of_ends Labels false true
      (actualCollaredSquare W hclock u LowerFibre hLower)
      (actualCollaredSquare W hclock' v LowerFibre hLower')
      (actualCollaredSquare_lower_mem W hclock u LowerFibre hLower)
      (actualCollaredSquare_upper_mem W hclock u LowerFibre Upper hLower hUpper)
      (actualCollaredSquare_lower_mem W hclock' v LowerFibre hLower')
      (actualCollaredSquare_upper_mem W hclock' v LowerFibre Upper hLower' hUpper') hOut hIn
  let B : PolygonClass (TopCat.of Target) Labels :=
    actualCollaredClass W hclock u LowerFibre Upper hLower hUpper -
      actualCollaredClass W hclock' v LowerFibre Upper hLower' hUpper'
  have hClosed : PolygonClass.boundary (X := TopCat.of Target) Labels B = 0 := by
    dsimp only [B]
    rw [map_sub, hBoundary, sub_self]
  exact pairArea_eq_two_pi_mul_originalDegree G φ edge P hW hR s
    (⟨B, hClosed⟩ : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker)

end Original

section OrdinaryCaps

variable {forward : Bool}
  {K K' : ContinuationData
    (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set
    (CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))}
  {input output : C(ChordInterval,
    CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))}
  {u : ContinuationStrip K lower upper input output}
  {v : ContinuationStrip K' lower upper input output}
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel (RemainingDart edge)))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))
    (BoundaryCoordinates n) ∞}

/-- Every pair of sufficiently late independent cuts of the two retained
ordinary cap records has physical area `2π` times its original graph degree.
The threshold comes from their actual full-product class comparison. -/
theorem retainedCappedWindow_area_eq_originalDegree
    (capsU : FullProductEndpointCaps W forward u LowerFibre Upper ψminus ψplus)
    (capsV : FullProductEndpointCaps W forward v LowerFibre Upper ψminus ψplus)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower (movingProfile W forward c) LowerFibre)
    (hUpper : ∀ c, upper c = Upper)
    (hSewnU : capsU.SewnReadbacks W) (hSewnV : capsV.SewnReadbacks W)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      area ((capsU.cappedWindow W hLower hUpper hSewnU j).polygonClass -
        (capsV.cappedWindow W hLower hUpper hSewnV k).polygonClass) =
        (2 * Real.pi) * ((∑ e : E,
          ev ((capsU.cappedWindow W hLower hUpper hSewnU j).polygonClass -
            (capsV.cappedWindow W hLower hUpper hSewnV k).polygonClass) e : ℤ) : ℝ) := by
  obtain ⟨N, hN⟩ := capsU.eventually_class_difference_eq_original W capsV hLower hUpper
    hSewnU hSewnV Gminus Gplus hendMinus hendPlus
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  exact Eq.mpr (congrArg (fun A : PolygonClass (TopCat.of Target) Labels ↦
      area A = (2 * Real.pi) * ((∑ e : E, ev A e : ℤ) : ℝ)) (hN j hj k hk))
    (actualCollaredClass_area_eq_originalDegree_of_endClocks G φ edge P hR s W
      (continuous_movingBoundaryClock forward) (continuous_movingBoundaryClock forward)
      u v hLower hUpper hLower hUpper rfl rfl)

end OrdinaryCaps

section RelativeCaps

variable {forward : Bool}
  {K K' : ContinuationData
    (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper lower' upper' : ChordInterval → Set
    (CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))}
  {input output : C(ChordInterval,
    CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))}
  {u : ContinuationStrip K lower upper input output}
  {v : ContinuationStrip K' lower' upper' input output}
  {clock clock' : ChordInterval → ℝ}
  {cutMinus cutPlus cutMinus' cutPlus' : ℝ}
  {n : ℕ} {ψminus ψplus : PartialDiffeomorph
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel (RemainingDart edge)))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient ((RemainingDart edge) → UnitSphere))
    (BoundaryCoordinates n) ∞}

/-- The original relative round-trip problem has the same physical
calibration for its two exact retained cap records, independently of
interior data, clocks, physical cut sequences, and late-cut indices. -/
theorem retainedRelativeCappedWindow_area_eq_originalDegree
    (capsU : SameEndFullProductEndpointCaps W forward u LowerFibre Upper ψminus ψplus
      (fun r ↦ clock (stripParameter r)) cutMinus cutPlus)
    (capsV : SameEndFullProductEndpointCaps W forward v LowerFibre Upper ψminus ψplus
      (fun r ↦ clock' (stripParameter r)) cutMinus' cutPlus')
    (hclock : Continuous clock) (hclock' : Continuous clock')
    (hPhysicalClock : ContDiff ℝ ∞ (fun r : ℝ ↦ clock (stripParameter r)))
    (hPhysicalClock' : ContDiff ℝ ∞ (fun r : ℝ ↦ clock' (stripParameter r)))
    (hStartU : clock chordStart = movingBoundaryClock forward chordStart)
    (hFinishU : clock chordFinish = movingBoundaryClock forward chordStart)
    (hStart : clock chordStart = clock' chordStart)
    (hFinish : clock chordFinish = clock' chordFinish)
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) LowerFibre)
    (hUpper : ∀ c, upper c = Upper)
    (hLower' : ∀ c, lower' c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)) LowerFibre)
    (hUpper' : ∀ c, upper' c = Upper)
    (hSewnU : capsU.SewnReadbacks W) (hSewnV : capsV.SewnReadbacks W)
    (hNegativeClock : ∀ r ≤ cutMinus,
      clock (stripParameter r) = movingBoundaryClock forward chordStart)
    (hPositiveClock : ∀ r, cutPlus ≤ r →
      clock (stripParameter r) = movingBoundaryClock forward chordStart)
    (hNegativeClock' : ∀ r ≤ cutMinus',
      clock' (stripParameter r) = movingBoundaryClock forward chordStart)
    (hPositiveClock' : ∀ r, cutPlus' ≤ r →
      clock' (stripParameter r) = movingBoundaryClock forward chordStart)
    (Gminus : CenteredBoundaryGeometry ψminus (output chordStart)
      (lower chordStart) (upper chordStart))
    (Gplus : CenteredBoundaryGeometry ψplus (input chordStart)
      (lower chordFinish) (upper chordFinish))
    (hendMinus : ∀ t, output t = output chordStart)
    (hendPlus : ∀ t, input t = input chordStart) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      area ((capsU.cappedWindow W hPhysicalClock hLower hUpper hSewnU j).polygonClass -
        (capsV.cappedWindow W hPhysicalClock' hLower' hUpper' hSewnV k).polygonClass) =
        (2 * Real.pi) * ((∑ e : E,
          ev ((capsU.cappedWindow W hPhysicalClock hLower hUpper hSewnU j).polygonClass -
            (capsV.cappedWindow W hPhysicalClock' hLower' hUpper' hSewnV k).polygonClass) e : ℤ) : ℝ) := by
  obtain ⟨N, hN⟩ := capsU.eventually_class_difference_eq_original_of_endClocks W capsV
    hclock hclock' hPhysicalClock hPhysicalClock' hStartU hFinishU hStart hFinish
    hLower hUpper hLower' hUpper' hSewnU hSewnV
    hNegativeClock hPositiveClock hNegativeClock' hPositiveClock'
    Gminus Gplus hendMinus hendPlus
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  exact Eq.mpr (congrArg (fun A : PolygonClass (TopCat.of Target) Labels ↦
      area A = (2 * Real.pi) * ((∑ e : E, ev A e : ℤ) : ℝ)) (hN j hj k hk))
    (actualCollaredClass_area_eq_originalDegree_of_endClocks G φ edge P hR s W
      hclock hclock' u v hLower hUpper hLower' hUpper' hStart hFinish)

end RelativeCaps

end JainFirst.Unconditional.ContinuationCollaredAreaDegree

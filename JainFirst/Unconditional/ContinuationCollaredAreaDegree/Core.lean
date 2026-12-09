module

public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.LowerDegree
public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.UpperDegree

/-!
# Physical area equals the original full-graph degree

Every closed labelled class in the actual fixed cylindrical pair is a sum
of the two genuine relative disc classes. The preceding geometric lower
and upper calibrations both use the already registered original graph
character. Additivity therefore proves the full-product `2π` calibration
on every closed class, with neither a new degree nor an area premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredAreaDegree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open GraphTrace NativeCylindricalReindex NativeCylindricalGraph
open CylindricalGraphBraneAttachment NativeCylindricalBroken.Characters
open JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (P : StripData (sphereProductForm (Dart E)))
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "L" => cobordismFixedBoundaryLower profile
  (compactSupport edge (chordFinalLower P G.vertexConstraint))
local notation "U" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "Labels" => stripLabels L U
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "ev" => movingEvaluation G φ edge (chordTimeOneHomeomorph P hω)
  (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s profile

local instance coreTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance coreTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "j₀" => lowerEmbedding G φ edge P hprofile
local notation "j₁" => upperEmbedding edge hR s
local notation "hj₀" => lowerEmbedding_range G φ edge P hprofile
local notation "hj₁" => upperEmbedding_range edge hR s
local notation "hL₀" => lowerEmbedding_isLagrangian G φ edge P hprofile
local notation "hL₁" => upperEmbedding_isLagrangian edge hR s

/-- On each actual boundary label, physical relative integration reads the
same original full-graph integer degrees. -/
theorem pairDiscArea_eq_two_pi_mul_originalDegree
    (b : Bool) (B : DiscClass (M := Target) (Labels b)) :
    pairDiscArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ b B =
      (2 * Real.pi) * ((∑ e : E,
        ev (PolygonClass.disc (X := TopCat.of Target) Labels b B) e : ℤ) : ℝ) := by
  cases b
  · exact pairDiscArea_lower_eq_two_pi_mul_originalDegree G φ edge P hprofile hR s B
  · exact pairDiscArea_upper_eq_two_pi_mul_originalDegree G φ edge P hprofile hR s B

/-- **Physical full-product area is `2π` times the sum of the ORIGINAL graph
degrees on every closed labelled class of the actual fixed cylinder.**
The ambient, both genuine Lagrangian labels, Hamiltonian time-one map,
relative integration character, and mixed degree normalization are retained.
The degree is the existing `movingEvaluation`, not one defined from area. -/
theorem pairArea_eq_two_pi_mul_originalDegree
    (B : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker) :
    pairArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ B.val =
      (2 * Real.pi) * ((∑ e : E, ev B.val e : ℤ) : ℝ) := by
  let := cylinderAmbient_simplyConnected RD
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := TopCat.of Target) Labels (Classical.arbitrary Target) false B.val B.property
  have hdegree : (∑ e : E, ev B.val e) =
      ∑ b : Bool, ∑ e : E,
        ev (PolygonClass.disc (X := TopCat.of Target) Labels b (z b)) e := by
    rw [hz, map_sum]
    simp only [Finset.sum_apply]
    exact Finset.sum_comm
  calc
    pairArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ B.val =
        ∑ b : Bool, pairArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁
          (PolygonClass.disc (X := TopCat.of Target) Labels b (z b)) := by
      rw [hz, map_sum]
    _ = ∑ b : Bool, (2 * Real.pi) * ((∑ e : E,
        ev (PolygonClass.disc (X := TopCat.of Target) Labels b (z b)) e : ℤ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro b _
      exact (pairArea_disc_eq_pairDiscArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ b (z b)).trans
        (pairDiscArea_eq_two_pi_mul_originalDegree G φ edge P hprofile hR s b (z b))
    _ = (2 * Real.pi) * ((∑ e : E, ev B.val e : ℤ) : ℝ) := by
      simp only [hdegree, Int.cast_sum, Finset.mul_sum]

/-- Two classes with the same labelled endpoint boundary obey the same
physical calibration on their actual signed difference. -/
theorem pairArea_sub_eq_two_pi_mul_originalDegree_sub
    (A B : PolygonClass (TopCat.of Target) Labels)
    (hboundary : PolygonClass.boundary (X := TopCat.of Target) Labels A =
      PolygonClass.boundary (X := TopCat.of Target) Labels B) :
    pairArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ A - pairArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ B =
      (2 * Real.pi) * ((∑ e : E, (ev A e - ev B e) : ℤ) : ℝ) := by
  have hc : PolygonClass.boundary (X := TopCat.of Target) Labels (A - B) = 0 := by
    rw [map_sub, hboundary, sub_self]
  simpa only [map_sub, Pi.sub_apply] using
    pairArea_eq_two_pi_mul_originalDegree G φ edge P hprofile hR s ⟨A - B, hc⟩

/-- The circulation exponents carry the manuscript's inverse sign, so their
sum calibrates the same physical area with coefficient `-2π`. -/
theorem pairArea_eq_neg_two_pi_mul_originalExponent
    (B : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker) :
    pairArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ B.val =
      -(2 * Real.pi) * ((∑ e : E,
        movingExponent G φ edge (chordTimeOneHomeomorph P hω)
          (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s profile B.val e : ℤ) : ℝ) := by
  rw [pairArea_eq_two_pi_mul_originalDegree G φ edge P hprofile hR s]
  simp only [movingExponent, LinearMap.neg_apply, Pi.neg_apply, Finset.sum_neg_distrib,
    Int.cast_neg, neg_mul_neg]

end JainFirst.Unconditional.ContinuationCollaredAreaDegree

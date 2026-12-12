module

public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core
public import JainFirst.Unconditional.CrossBlock.Energy.FactorReductionFinal
public import JainFirst.Pairwise.NativeCylindricalFactorContracts
import all JainFirst.Pairwise.CylindricalGraphBraneAttachmentLower
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-! On the actual cylinder, compare the native Maslov character with
the original full-graph degree, on closed classes only. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open GraphTrace NativeCylindricalReindex NativeCylindricalGraph
open CylindricalGraphBraneAttachment NativeCylindricalBroken.Characters
open JainFirst.Unconditional.CrossBlock NativeCylindricalFactor ContinuationCollaredAreaDegree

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

local instance cylinderCalibrationTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance cylinderCalibrationTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "j₀" => lowerEmbedding G φ edge P hprofile
local notation "j₁" => upperEmbedding edge hR s
local notation "hj₀" => lowerEmbedding_range G φ edge P hprofile
local notation "hj₁" => upperEmbedding_range edge hR s
local notation "hL₀" => lowerEmbedding_isLagrangian G φ edge P hprofile
local notation "hL₁" => upperEmbedding_isLagrangian edge hR s

theorem cylinder_calibrated
    {L₀ L₁ : Set Target}
    (hr₀ : range j₀ = L₀) (hr₁ : range j₁ = L₁)
    (C : MixedStageCobordismRelativeSections RD (stripLabels L₀ L₁))
    (hC₀ : ∀ x (hx : j₀ x ∈ L₀), C.plane false ⟨j₀ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent RD j₀ x)
    (hC₁ : ∀ x (hx : j₁ x ∈ L₁), C.plane true ⟨j₁ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent RD j₁ x) :
    PairMonotone RD j₀ j₁ hr₀ hr₁ C hL₀ hL₁ := by
  let k := movedLowerEmbedding G φ edge P
  let q := remainingEmbedding edge s
  have he₀ : L₀ = cobordismFixedBoundaryLower profile (range k) :=
    hr₀.symm.trans (cobordismFixedBoundaryLowerEmbedding_range hprofile k)
  have he₁ : L₁ = cobordismFixedBoundaryUpper hR (range q) :=
    hr₁.symm.trans (cobordismFixedBoundaryUpperEmbedding_range hR q)
  subst he₀
  subst he₁
  apply pairMonotone_of_pairDiscMonotone
  exact pairDiscMonotone_of_factors' RD j₀ j₁ hR (Fact.out (p := R < 1 / 8)) hprofile
    k (movedLowerEmbedding_range_isClosed G φ edge P)
    (by simpa only [k,movedLowerEmbedding,SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      (movedLowerParam_isLagrangian G φ edge P).isLagrangianMap)
    q (remainingEmbedding_range_isClosed edge s)
    (remainingEmbedding_lagrangian edge s).isLagrangianMap (remainingEmbedding_range_nonempty edge s)
    hr₀ hr₁ C hC₀ hC₁ hL₀ hL₁
    (movedLower_existingFactorMaslovArea G φ edge P)
    (remaining_existingFactorMaslovArea G φ edge s)

theorem cylinder_maslov_degree
    (C : MixedStageCobordismRelativeSections RD Labels)
    (hC₀ : ∀ x (hx : j₀ x ∈ L), C.plane false ⟨j₀ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent RD j₀ x)
    (hC₁ : ∀ x (hx : j₁ x ∈ U), C.plane true ⟨j₁ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent RD j₁ x)
    (B : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker) :
    C.maslov B = 2 * ∑ e : E, ev B.val e := by
  have h := cylinder_calibrated G φ edge P hprofile hR s hj₀ hj₁ C hC₀ hC₁ B
  have d := pairArea_eq_two_pi_mul_originalDegree G φ edge P hprofile hR s B
  have he : (C.maslov B : ℝ) = ((2 * ∑ e : E, ev B.val e : ℤ) : ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [← h,d,Int.cast_mul,Int.cast_ofNat]
    ring
  exact_mod_cast he

end JainFirst.Unconditional.FixedContinuationEnergy

module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationFrameField
public import JainFirst.Floer.V4.PairExistence.StripParameterInverse
import all JainFirst.Floer.Strip

/-! The actual inverse rotation chart has a genuine within-strip differential at each end source point. -/

public noncomputable section

open Filter Function Manifold Set
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800
set_option maxHeartbeats 3000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "w" => heightGraphStripStraightenedMap G X Y φ u

variable (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
  (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)

/-- Smoothness on the actual source patch gives differentiability within the
whole closed strip at any of its points, including either boundary. -/
theorem differentiableWithinAt_roundGraphRotationChartField_inverse
    {z : Point} (hz : z ∈ closedStrip) (hs : stripMap w z ∈ (ψ.source : Set P)) :
    DifferentiableWithinAt ℝ
      (fun y : Point ↦ (roundGraphRotationChartField G φ u T ψ y).inverse) closedStrip z := by
  let U : Set Point := stripMap w ⁻¹' (ψ.source : Set P)
  have hPar : Continuous stripParameter :=
    (contDiff_stripParameter_val (n := ∞)).continuous.subtype_mk _
  have hQ : Continuous (fun z : Point ↦ (stripParameter z.1, chordParameter z.2)) :=
    (hPar.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)
  have hw : Continuous (stripMap w) :=
    (heightGraphStripStraightenedMap G X Y φ u).continuous.comp hQ
  have hU : IsOpen U := ψ.open_source.preimage hw
  have hSource : z ∈ U := hs
  have hSmooth := (roundGraphRotationChartField_smooth G φ u T ψ (U := U) (fun _ hz ↦ hz.1)).2
  exact ((hSmooth z ⟨hSource, hz⟩).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hSource)) self_mem_nhdsWithin)

end JainFirst.Floer.V4


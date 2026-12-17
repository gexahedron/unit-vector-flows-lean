module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecoveryEstimate
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
public import JainFirst.Floer.V4.PairExistence.RoundGraphAmbientDifferenceDecay
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.Strip

/-! Actual weighted states recovered from nearby native strip maps. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "L" X => V2.decoratedLabels G X
local notation "ι" => sphereProductInclusion D

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (A : Floer.StripData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E)))
  {input output : HamiltonianChord (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) A (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u w : Floer.Strip (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) A
    (L₀ := V2.decoratedLabels G X) (L₁ := V2.decoratedLabels G Y) input output)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
    (HeightGraphStripMap.ofStrip G X Y u)))

local notation "u₀" => HeightGraphStripMap.ofStrip G X Y u
local notation "a" => roundGraphSpatialFeatures G φ u₀ T
local notation "χ" => roundGraphSpatialFeatureMap G φ u₀ T
local notation "e" => (fun z : Point ↦ ι (stripMap (w.map : C(Square, P)) z) -
  ι (stripMap (u.map : C(Square, P)) z))
local notation "planes" => roundGraphSpatialPlanes G φ u₀ T

include A u w T in
/-- The actual inverse tube coordinates give a regional weighted state
with precisely the original native map. The geometric boundary trace and
ambient decay are stated explicitly for composition with their separate proofs. -/
theorem exists_roundGraphSpatialRecovery_state
    {δ rate ρ : ℝ} (hrate : δ < rate) (hρ : 0 < ρ)
    (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u₀ T)
    (U : Set Features) (hU : IsOpen U) (hKU : range a ⊆ U)
    (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (hzero : ∀ s : Square, Q (a s, 0) = 0)
    (hRecovery : ∀ (s : Square) (y : P), ‖ι y - ι (u.map s)‖ < ρ →
      let x := Q (a s, ι y - ι (u.map s))
      x ∈ ball (0 : Fibre) (S.radius / 2) ∧
        roundGraphSpatialCompactTube G φ u₀ T (s, x) = y)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ u₀ T z)
    (hsmall : ∀ z ∈ closedStrip, ‖e z‖ ≤ ρ / 2)
    (hplanes : ∀ s, Q (χ (s, 0), e (s, 0)) ∈ planes false s ∧
      Q (χ (s, 1), e (s, 1)) ∈ planes true s)
    (hDecay : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖e z‖ + ‖fderivWithin ℝ e closedStrip z‖ ≤ C * Real.exp (-rate * |z.1|)) :
    ∃ b : StripW1p δ planes 4, b ∈ S.region ∧ S.map b = w.map ∧
      ∀ z ∈ closedStrip, S.fullBoundedValue b z = Q (χ z, e z) := by
  let ξ := fun z : Point ↦ Q (χ z, e z)
  have he : ContDiffOn ℝ ∞ e closedStrip :=
    (((sphereProductInclusion_contMDiff D).comp_contMDiffOn w.smooth).contDiffOn).sub
      (((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn)
  have hξ : ContDiffOn ℝ ∞ ξ closedStrip :=
    contDiffOn_roundGraphSpatialRecovery_comp G φ u₀ T hρ U hKU Q hQ e he hsmall
  obtain ⟨B, hB, hBound⟩ := exists_roundGraphSpatialRecovery_firstJet_bound
    G φ u₀ T hρ U hU hKU Q hQ e he hsmall hzero background hJet
  obtain ⟨C, R, _, _, hD⟩ := hDecay
  have hdec : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
        fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤
          (B * C) * Real.exp (-(rate * |z.1|)) := by
    intro z hz hR
    calc
      _ ≤ B * (‖e z‖ + ‖fderivWithin ℝ e closedStrip z‖) := hBound z hz
      _ ≤ B * (C * Real.exp (-rate * |z.1|)) := mul_le_mul_of_nonneg_left (hD z hz hR) hB.le
      _ = _ := by rw [neg_mul, mul_assoc]
  have hRecovered (z : Point) (hz : z ∈ closedStrip) :
      ξ z ∈ ball (0 : Fibre) (S.radius / 2) ∧ S.tube (z, ξ z) = stripMap w.map z := by
    have h := hRecovery (stripParameter z.1, chordParameter z.2) (stripMap w.map z)
      ((hsmall z hz).trans_lt (by linarith))
    change ξ z ∈ ball (0 : Fibre) (S.radius / 2) ∧
      roundGraphSpatialCompactTube G φ u₀ T
        ((stripParameter z.1, chordParameter z.2), ξ z) = stripMap w.map z at h
    rw [← hTube, S.compactTube_pullback] at h
    exact h
  obtain ⟨b, hb, hraw, hvalue⟩ := S.exists_regional_state_of_exp_decay hrate
    (r := S.radius / 2) (half_pos S.radius_pos).le (by linarith [S.radius_pos]) ξ hξ hplanes
    (fun z hz ↦ (mem_ball_zero_iff.mp (hRecovered z hz).1).le) hdec
  exact ⟨b, hb, S.map_eq_of_smooth_representative b hb ξ hξ hraw w.map
    (fun z hz ↦ (hRecovered z hz).2), hvalue⟩

end JainFirst.Floer.V4

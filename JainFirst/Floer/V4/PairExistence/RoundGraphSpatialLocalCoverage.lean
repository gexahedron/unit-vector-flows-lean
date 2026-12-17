module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecoveryMembership
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialReverseTrace
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Application

/-! Coverage of an actual compact-open neighborhood of a native strip. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "L" X => V2.decoratedLabels G X
local notation "ι" => sphereProductInclusion D

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Every sufficiently close actual native strip is represented in the
same completed tube region. Closeness is only in the native map topology;
the weighted state and its genuine boundary traces are constructed. -/
theorem exists_roundGraphSpatialTube_native_map_ball
    (A : StripData (I := Iₛ) (sphereProductForm D))
    {input output : HamiltonianChord (I := Iₛ) A (L X) (L Y)}
    (u : Strip A input output)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
      (HeightGraphStripMap.ofStrip G X Y u)))
    {δ rate : ℝ} (hrate : δ < rate)
    (S : SpatialStripTube Iₛ (M := P) δ
      (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z =
      roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z)
    (hEnd : ∀ (w : Strip A input output) (out : Bool) (k : ℕ),
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
        (if out then s ≤ -R else R ≤ s) →
        ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap w.map z) -
          ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
            C * Real.exp (-rate * |s|)) :
    ∃ ε > (0 : ℝ), ∀ w : Strip A input output, dist w.map u.map < ε →
      ∃ b : StripW1p δ (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T) 4,
        b ∈ S.region ∧ S.map b = w.map := by
  let u₀ := HeightGraphStripMap.ofStrip G X Y u
  let a := roundGraphSpatialFeatures G φ u₀ T
  let χ := roundGraphSpatialFeatureMap G φ u₀ T
  obtain ⟨ρ, U, Q, hρ, hU, hKU, hQ, hzero, hRecovery⟩ :=
    exists_roundGraphSpatialRecovery G φ u₀ T (half_pos S.radius_pos)
  have hWide : ∀ (q : Square) (y : P), ‖ι y - ι (u₀.map q)‖ < ρ →
      Q (a q, ι y - ι (u₀.map q)) ∈ ball (0 : Fibre) S.radius ∧
      roundGraphSpatialCompactTube G φ u₀ T (q, Q (a q, ι y - ι (u₀.map q))) = y := by
    intro q y hy
    exact ⟨ball_subset_ball (half_le_self S.radius_pos.le) (hRecovery q y hy).1,
      (hRecovery q y hy).2⟩
  obtain ⟨ε₀, hε₀, _, hTrace⟩ := exists_roundGraphSpatialRecovery_boundary_radius
    G φ u₀ T S hTube hρ Q hKU hQ.continuousOn hzero hWide
  let ε := min (ρ / 2) ε₀
  have hε : 0 < ε := lt_min (half_pos hρ) hε₀
  refine ⟨ε, hε, fun w hw ↦ ?_⟩
  let e := fun z : Point ↦ ι (stripMap w.map z) - ι (stripMap u.map z)
  have hDist (x y : P) : ‖ι x - ι y‖ = dist x y := by
    rw [← dist_eq_norm, dist_pi_def, dist_pi_def]
    rfl
  have hClose (q : Square) : ‖ι (w.map q) - ι (u.map q)‖ < ε := by
    rw [hDist]
    exact ((ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist w.map u.map)) q).trans_lt hw
  have hsmall : ∀ z ∈ closedStrip, ‖e z‖ ≤ ρ / 2 :=
    fun z _ ↦ (hClose (stripParameter z.1, chordParameter z.2)).le.trans (min_le_left _ _)
  have hSide (side : Bool) (s : ℝ) :
      let q : Square := (stripParameter s, if side then chordFinish else chordStart)
      Q (a q, ι (w.map q) - ι (u.map q)) ∈ roundGraphSpatialPlanes G φ u₀ T side s := by
    let q : Square := (stripParameter s, if side then chordFinish else chordStart)
    have hSupport : w.map q ∈ (graphBranes G φ (V2.decoration (if side then Y else X))).support := by
      rw [graphBranes_support]
      cases side
      · exact w.atLower (stripParameter s)
      · exact w.atUpper (stripParameter s)
    exact hTrace side s (w.map q) hSupport ((hClose q).trans_le (min_le_right _ _))
  have hp₀ : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
  have hp₁ : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
  have hplanes : ∀ s,
      Q (χ (s, 0), e (s, 0)) ∈ roundGraphSpatialPlanes G φ u₀ T false s ∧
      Q (χ (s, 1), e (s, 1)) ∈ roundGraphSpatialPlanes G φ u₀ T true s := by
    intro s
    constructor
    · change Q (a (stripParameter s, chordParameter 0),
        ι (w.map (stripParameter s, chordParameter 0)) -
        ι (u.map (stripParameter s, chordParameter 0))) ∈ _
      rw [hp₀]
      exact hSide false s
    · change Q (a (stripParameter s, chordParameter 1),
        ι (w.map (stripParameter s, chordParameter 1)) -
        ι (u.map (stripParameter s, chordParameter 1))) ∈ _
      rw [hp₁]
      exact hSide true s
  have hDecay := exists_roundGraphAmbientDifference_firstJet_decay G A u w rate (hEnd u) (hEnd w)
  obtain ⟨b, hb, hmap, _⟩ := exists_roundGraphSpatialRecovery_state
    G φ A u w T hrate hρ S hTube U hU hKU Q hQ hzero hRecovery background hJet hsmall hplanes hDecay
  exact ⟨b, hb, hmap⟩

end JainFirst.Floer.V4

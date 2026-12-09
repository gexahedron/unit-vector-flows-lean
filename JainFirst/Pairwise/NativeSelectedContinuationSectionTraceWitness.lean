module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionTube

/-! Retain the raw tube and the actual embedded geometric trace data *before*
projection to the physical continuation chart. This opt-in strengthening uses
the checked physical gauge; the ordinary Tube module and its consumers need
not be changed. The raw and physical charts share one exact state space. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "ContTarget(" D ")" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "ContFibre(" D ")" => ((ℂ × (R² × R²)) × (D → R²))
local notation "ContModel(" D ")" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Build an actual weighted tube about the full moving comparison strip by
one two-sided compact tube and the chart-only inverse of the tapered shear.
The final map is in the physical target, with both original boundary supports
and with every point of both original full chords. -/
theorem exists_planarGauge_movingWeightedTube_with_traceWitness
    (j₀ : SmoothEmbedding I₀ ContModel(D) ∞ N₀ ContTarget(D)) (j₁ : SmoothEmbedding I₁ ContModel(D) ∞ N₁ ContTarget(D))
    (K : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K)
    (u : C(Square, ContTarget(D)))
    (frame : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D)
      (planarGaugePullbackCenter W forward u))
    (hu : ContMDiffOn 𝓘(ℝ, Point) ContModel(D) ∞ (stripMap u) Floer.closedStrip)
    (hu₀ : ∀ c, u (c, chordStart) ∈ cobordismFixedBoundaryLower (movingProfile W forward c) K)
    (hu₁ : ∀ c, u (c, chordFinish) ∈ range j₁) (δ : ℝ) (hδ : 0 ≤ δ) :
    let v := planarGaugePullbackCenter W forward u
    let i := cobordismFixedBoundary_fullAmbientInclusion D
    ∃ T : CobordismFixedBoundaryCompactTube i j₀ j₁ v frame.matrix,
    ∀ r : ℝ, 0 < r → r ≤ T.radius →
    ∃ (hv₀ : ∀ c, v (c, chordStart) ∈ range j₀)
      (hv₁ : ∀ c, v (c, chordFinish) ∈ range j₁),
    let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ v frame.frame hv₀ hv₁
    ∃ (Raw S : SpatialStripTube ContModel(D) (M := ContTarget(D)) δ planes),
      Raw.compactTube = T.tube ∧ Raw.radius = r ∧
      (∀ w a (h0 : (0 : ContFibre(D)) ∈ ball 0 Raw.radius),
        ((Raw.tube_frame w 0 h0).symm a : ContFibre(D)) =
          (frame.frame (stripParameter w.1, chordParameter w.2) a : ContFibre(D))) ∧
      S = Raw.postcomposeContinuationGauge (taperedContinuationTubeGauge W forward) ∧
      S.radius = r ∧
      (∀ q x, S.compactTube (q, x) =
        planarGaugeMotion W (taperedGaugeClock forward q) (T.tube (q, x))) ∧
      S.map 0 = u ∧
      (∀ b t, S.map b (chordStart, t) = u (chordStart, t) ∧
        S.map b (chordFinish, t) = u (chordFinish, t)) ∧
      ∀ b ∈ S.region, ∀ s,
        S.map b (stripParameter s, chordStart) ∈
          cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s)) K ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁ := by
  dsimp only
  let v := planarGaugePullbackCenter W forward u
  have hv := planarGaugePullbackCenter_smooth W forward u hu
  have hv₀ (c : ChordInterval) : v (c, chordStart) ∈ range j₀ := by
    rw [hj₀]
    exact planarGaugePullbackCenter_lower W forward u c K (hu₀ c)
  have hv₁ (c : ChordInterval) : v (c, chordFinish) ∈ range j₁ := by
    change planarGaugePullbackCenter W forward u (c, chordFinish) ∈ range j₁
    rw [planarGaugePullbackCenter_upper]
    exact hu₁ c
  obtain ⟨C⟩ := exists_cobordismFixedBoundary_compactNativeTube
    (cobordismFixedBoundary_fullAmbientInclusion D) j₀ j₁ v frame.matrix frame.frame
    frame.matrix_eq hv₀ hv₁
  refine ⟨C, fun r hr hrC ↦ ?_⟩
  obtain ⟨S, hCompact, hRad, hCenter, hOriginFrame, hEnds, hSides⟩ :=
    exists_nativeContinuationWeightedTube_retainingCompact
      (cobordismFixedBoundary_fullAmbientInclusion D) j₀ j₁ v frame.matrix frame.frame
      frame.matrix_eq hv₀ hv₁ hv frame.matrix_smooth C r hr hrC δ hδ
  let g : ContinuationTubeGauge ContModel(D) (M := ContTarget(D)) := taperedContinuationTubeGauge W forward
  let T := S.postcomposeContinuationGauge g
  have hpush (q : Square) : g.action q (v q) = u q :=
    planarGaugePullbackCenter_push W forward u q
  refine ⟨hv₀, hv₁, S, T, hCompact, hRad, hOriginFrame, rfl, hRad, ?_, ContinuousMap.ext fun q ↦ ?_, ?_, ?_⟩
  · intro q x
    change planarGaugeMotion W (taperedGaugeClock forward q) (S.compactTube (q, x)) = _
    rw [hCompact]
  · rw [show T.map 0 q = _ from S.postcomposeContinuationGauge_map_apply g 0 q, hCenter, hpush]
  · intro b t
    simp only [T, SpatialStripTube.postcomposeContinuationGauge_map_apply, (hEnds b t).1,
      (hEnds b t).2, hpush, and_self]
  · intro b hb s
    obtain ⟨hBottom, hTop⟩ := hSides b (by simpa only [T, SpatialStripTube.postcomposeContinuationGauge_region] using hb) s
    rw [hj₀] at hBottom
    simp only [T, SpatialStripTube.postcomposeContinuationGauge_map_apply]
    have hBot : g.action (stripParameter s, chordStart) (S.map b (stripParameter s, chordStart)) =
        planarGaugeMotion W (movingBoundaryClock forward (stripParameter s))
          (S.map b (stripParameter s, chordStart)) := by
      change planarGaugeMotion W (taperedGaugeClock forward (stripParameter s, chordStart)) _ = _
      simp [taperedGaugeClock]
    have hTopEq : g.action (stripParameter s, chordFinish) (S.map b (stripParameter s, chordFinish)) =
        S.map b (stripParameter s, chordFinish) := planarGaugeMotion_upper W forward _ _
    rw [hBot, hTopEq]
    exact ⟨(planarGaugeMotion_lower_iff W forward _ _ K).2 hBottom, hTop⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

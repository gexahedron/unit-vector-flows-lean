module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialWeightedCoverage
public import JainFirst.Native.StripAnalysis.AmbientStripJetDifference
import all JainFirst.Native.StripAnalysis.AmbientWeightedTopology

/-! Actual state-coordinate continuity at a center of the common ambient carrier. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {V E Z : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  [TopologicalSpace Z] (maps : Z → HeightGraphStripMap G X Y) (z₀ : Z)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (maps z₀)))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "i" => sphereProductInclusion D
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A chart remembers the literal physical maps of every sufficiently near
member of the fixed ambient carrier, even when the parameter varies. The
state coordinate tends to zero in the original growing weighted norm. -/
theorem exists_roundGraphSpatial_weightedReadout
    {δ : ℝ} (hδ : 0 ≤ δ)
    (S : SpatialStripTube Iₛ (M := P) δ (roundGraphSpatialPlanes G φ (maps z₀) T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ (maps z₀) T)
    (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ (maps z₀) T w)
    (reference : Point → Ambient) (hReference : ContDiffOn ℝ 1 reference closedStrip)
    (hMem : ∀ z, MemLp (ambientStripJet i reference δ (maps z).map) 4 μ)
    (hCont : ContinuousAt (fun z ↦ (hMem z).toLp (ambientStripJet i reference δ (maps z).map)) z₀) :
    ∃ read : Z → StripW1p δ (roundGraphSpatialPlanes G φ (maps z₀) T) 4,
      read z₀ = 0 ∧ ContinuousAt read z₀ ∧
      ∀ᶠ z in 𝓝 z₀, read z ∈ S.core ∧ S.map (read z) = (maps z).map := by
  classical
  obtain ⟨η, hη, C, hC, hCover⟩ :=
    exists_roundGraphSpatialTube_weightedMapBall G φ (maps z₀) T hδ S hTube background hJet
  let f (z : Z) (w : Point) := i (stripMap (maps z).map w) - reference w
  let jet (z : Z) := (hMem z).toLp (ambientStripJet i reference δ (maps z).map)
  have hSmooth (z : Z) : ContDiffOn ℝ 1 (f z) closedStrip :=
    ((((sphereProductInclusion_contMDiff D).comp_contMDiffOn (maps z).smooth).contDiffOn).of_le
      (by simp)).sub hReference
  have hLocal (z : Z) (hz : ‖jet z - jet z₀‖ < η) :
      ∃ b : StripW1p δ (roundGraphSpatialPlanes G φ (maps z₀) T) 4,
        b ∈ S.core ∧ S.map b = (maps z).map ∧ ‖b‖ ≤ C * ‖jet z - jet z₀‖ := by
    obtain ⟨hm, heq⟩ := exists_memLp_stripJet_sub δ 4
      (hSmooth z) (hSmooth z₀) (hMem z) (hMem z₀)
    let e (w : Point) := i (stripMap (maps z).map w) - i (stripMap (maps z₀).map w)
    have hDiff : f z - f z₀ = e := by
      funext w
      exact sub_sub_sub_cancel_right _ _ _
    have hm' : MemLp (stripJet δ e) 4 μ := by
      rw [← hDiff]
      exact hm
    have heq' : hm'.toLp (stripJet δ e) = jet z - jet z₀ := by
      calc
        _ = hm.toLp (stripJet δ (f z - f z₀)) := by
          apply Lp.ext
          filter_upwards [hm'.coeFn_toLp, hm.coeFn_toLp] with w h₁ h₂
          rw [h₁, h₂, hDiff]
        _ = _ := heq
    have h := hCover (maps z) hm'
    rw [heq'] at h
    exact h hz
  let read (z : Z) : StripW1p δ (roundGraphSpatialPlanes G φ (maps z₀) T) 4 :=
    if hz : ‖jet z - jet z₀‖ < η then (hLocal z hz).choose else 0
  have hRead (z : Z) (hz : ‖jet z - jet z₀‖ < η) :
      read z ∈ S.core ∧ S.map (read z) = (maps z).map ∧
        ‖read z‖ ≤ C * ‖jet z - jet z₀‖ := by
    rw [show read z = (hLocal z hz).choose from dite_eq_left hz]
    exact (hLocal z hz).choose_spec
  have hRead₀ : read z₀ = 0 := norm_eq_zero.1 (le_antisymm
    (by simpa using (hRead z₀ (by simpa using hη)).2.2) (norm_nonneg _))
  have hNear : ∀ᶠ z in 𝓝 z₀, ‖jet z - jet z₀‖ < η := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 hCont.tendsto η hη
  refine ⟨read, hRead₀, ?_, hNear.mono fun z hz ↦ ⟨(hRead z hz).1, (hRead z hz).2.1⟩⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hsmall : ∀ᶠ z in 𝓝 z₀, ‖jet z - jet z₀‖ < ε / C := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.1 hCont.tendsto (ε / C) (div_pos hε hC)
  filter_upwards [hNear, hsmall] with z hz hs
  rw [hRead₀, dist_zero_right]
  exact ((hRead z hz).2.2).trans_lt (by rwa [mul_comm, ← lt_div_iff₀ hC])

end JainFirst.Floer.V4

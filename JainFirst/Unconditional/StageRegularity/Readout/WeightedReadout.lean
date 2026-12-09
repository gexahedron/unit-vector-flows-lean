module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Readout.WeightedCoverage
public import JainFirst.Native.StripAnalysis.AmbientStripJetDifference
import all JainFirst.Native.StripAnalysis.AmbientWeightedTopology

/-!
# Weighted readout of mixed-stage compatible cores (package W)

Mixed-stage analogue of `RoundGraphWeightedReadout.lean` (`exists_roundGraphSpatial_weightedReadout`):
compatible cores of a stage whose weighted ambient jets against one `C¹` reference are in `L⁴`
and continuous at `z₀` are read, near `z₀`, as states of the smooth core of a centred tube at
`maps z₀`, continuously at `z₀`, with `read z₀ = 0` and the literal maps.

`weightedReadout : WeightedReadout G φ` proves the package statement of `Interfaces.lean` with no
further hypothesis.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 150000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Weighted readout.** A centred tube at `maps z₀` (canonical compact tube, bounded background
equal to the true jet on the closed strip) reads every compatible core `maps z` of the same stage
near `z₀` in the weighted ambient jet topology (against one `C¹` reference `ref`) as a state of its
smooth core with the literal map of `maps z`; the reading vanishes at `z₀` and is continuous
there. -/
theorem exists_mixedStageCompatibleCoreSpatial_weightedReadout
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
    {Z : Type} [TopologicalSpace Z] {stage : Finset E}
    (maps : Z → MixedStageCompatibleCoreMap G stage) (z₀ : Z)
    (T : StripProductTransport ((maps z₀).straightened axes))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ axes (maps z₀) T))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes (maps z₀) T)
    (background : ℝ × ℝ →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ w ∈ Floer.closedStrip,
      background w = mixedStageCompatibleCoreSpatialJetAt G axes (maps z₀) T w)
    (reference : ℝ × ℝ → (Dart E → Vec3))
    (hReference : ContDiffOn ℝ 1 reference Floer.closedStrip)
    (hMem : ∀ z, MemLp (ambientStripJet (sphereProductInclusion (Dart E)) reference δ (maps z).map) 4
      (volume.restrict Floer.openStrip))
    (hCont : ContinuousAt (fun z ↦ (hMem z).toLp
      (ambientStripJet (sphereProductInclusion (Dart E)) reference δ (maps z).map)) z₀) :
    ∃ read : Z → StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes (maps z₀) T) 4,
      read z₀ = 0 ∧ ContinuousAt read z₀ ∧
      ∀ᶠ z in 𝓝 z₀, read z ∈ S.core ∧ S.map (read z) = (maps z).map := by
  classical
  let i := sphereProductInclusion (Dart E)
  obtain ⟨η, hη, C, hC, hCover⟩ :=
    exists_mixedStageCompatibleCoreSpatialTube_weightedMapBall G φ axes (maps z₀) T hδ S hTube
      background hJet
  let f (z : Z) (w : ℝ × ℝ) := i (stripMap (maps z).map w) - reference w
  let jet (z : Z) := (hMem z).toLp (ambientStripJet i reference δ (maps z).map)
  have hSmooth (z : Z) : ContDiffOn ℝ 1 (f z) Floer.closedStrip :=
    ((((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn (maps z).smooth).contDiffOn).of_le
      (by simp)).sub hReference
  have hLocal (z : Z) (hz : ‖jet z - jet z₀‖ < η) :
      ∃ b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes (maps z₀) T) 4,
        b ∈ S.core ∧ S.map b = (maps z).map ∧ ‖b‖ ≤ C * ‖jet z - jet z₀‖ := by
    obtain ⟨hm, heq⟩ := exists_memLp_stripJet_sub δ 4
      (hSmooth z) (hSmooth z₀) (hMem z) (hMem z₀)
    let e (w : ℝ × ℝ) := i (stripMap (maps z).map w) - i (stripMap (maps z₀).map w)
    have hDiff : f z - f z₀ = e := by
      funext w
      exact sub_sub_sub_cancel_right _ _ _
    have hm' : MemLp (stripJet δ e) 4 (volume.restrict Floer.openStrip) := by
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
  let read (z : Z) : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes (maps z₀) T) 4 :=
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

/-- **Package W.** `WeightedReadout G φ` holds, with no hypothesis beyond the graph data. -/
theorem weightedReadout {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : WeightedReadout G φ := by
  intro a Z _ s maps z₀ T δ hδ S hTube bg hJet ref hRef hMem hCont
  exact exists_mixedStageCompatibleCoreSpatial_weightedReadout G φ a maps z₀ T hδ S hTube bg hJet
    ref hRef hMem hCont

end JainFirst.Unconditional.StageRegularity

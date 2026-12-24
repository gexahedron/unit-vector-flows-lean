module

public import JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameJetBound
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameTrace
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialAmbientJetBound
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialCoordinateJets
public import JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Floer.Strip

/-!
# Off-centre coordinate jets and frame maps in the data of `FrameConjugacy` (package T1)

The plan (`research/agents/mixed_regularity/survey/PLAN.md`, risk of T2) asks that the off-centre
first-jet bounds need no more than the stated fields of `FrameConjugacy`. This module checks that:
every lemma below takes **exactly** the data quantified in `FrameConjugacy`
(`Interfaces.lean:343`) — a compatible core `m₀` of the stage, a transport `T₀`, the true jet
background `bg₀`, a tube `S₀` with the canonical compact tube, an open jet domain `W₀` inside the
coefficient domain with `bg₀ ∈ boundedCompositionDomain W₀`, a state `b ∈ S₀.core` with
`S₀.map b = u.map`, and any completed physical section `C` of `u` — and nothing else (the
Hamiltonian hypothesis and the smoothness fields `hg₀ hf₀` of `FrameConjugacy` are not needed here).

* `mixedStageOffCentre_coordinateFirstJet_bound` (template
  `RoundGraphRelativeStripRegular.exists_coordinateFirstJet_bound`): the off-centre coordinate
  `S₀.fullBoundedValue b` is smooth on the closed strip with bounded derivative; the bound on the
  physical map comes from the jet background of `C` (`exists_…_centreAmbient_deriv_bound`).
* `mixedStageOffCentre_frameChange_memLp` (template `…frameChange_memLp`): the frame changes in both
  directions between `(S₀, b)` and the centred tube `(C.tube, 0)` are bounded smooth multipliers
  with bounded jet fields, with the literal coefficient-domain memberships.
* `exists_mixedStageOffCentre_frameMaps` (template `…exists_frameMaps`): the two frame changes are
  mutually inverse `StripFibreMap`s between the planes of `S₀` and the retained planes `C.planes`.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.SelectedSection
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "ι" => sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

-- Project before specializing the full chart realization to the sphere product.
private theorem realized_weight_pos
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
    {i o : HamiltonianChord A L₀ L₁} {δ : ℝ} {lower upper : BraneData I M}
    (c : StripSectionChart A i o 4 δ) (h : c.SectionRealized A i o lower upper) :
    0 < δ := h.2.2.2.1

variable (axes : Dart E → Vec3) {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  (m₀ : MixedStageCompatibleCoreMap G stage) {i o : mixedStageChord G A stage}
  (u : Strip A i o) {δ : ℝ}
  (T₀ : StripProductTransport (m₀.straightened axes))
  (bg₀ : (ℝ × ℝ) →ᵇ RoundGraphSpatialJetFeatures E)
  (hbg₀ : ∀ w ∈ Floer.closedStrip, bg₀ w = mixedStageCompatibleCoreSpatialJetAt G axes m₀ T₀ w)
  (S₀ : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀))
  (hS₀ : S₀.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes m₀ T₀)
  (W₀ : Set (RoundGraphSpatialJetFeatures E))
  (hDom₀ : W₀ ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S₀.radius ⊆
    roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m₀)
  (hBg₀ : bg₀ ∈ boundedCompositionDomain W₀)
  (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀) 4)
  (hb : b ∈ S₀.core) (hMap : S₀.map b = u.map)
  (C : CompletedPhysicalSection G φ axes u δ)

include hbg₀ hS₀ hDom₀ hBg₀ hb hMap C in
/-- **Off-centre coordinate jets.** In the data of `FrameConjugacy`, the off-centre coordinate
`S₀.fullBoundedValue b` is smooth on the closed strip and has bounded derivative. The bound on the
represented physical map `u` comes from the jet background of the completed section `C`. -/
theorem mixedStageOffCentre_coordinateFirstJet_bound :
    ContDiffOn ℝ ∞ (S₀.fullBoundedValue b) Floer.closedStrip ∧
      ∃ K ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
        ‖fderivWithin ℝ (S₀.fullBoundedValue b) Floer.closedStrip z‖ ≤ K := by
  have hs := contDiffOn_mixedStageCompatibleCoreSpatial_fullBoundedValue G φ axes m₀ T₀ S₀ b hb
  obtain ⟨M, hM, hB⟩ := exists_mixedStageCompatibleCoreSpatial_centreAmbient_deriv_bound
    G φ axes (core u) C.frame C.background C.background_eq
  have hCurrent : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (ι ∘ stripMap (S₀.map b)) Floer.closedStrip z‖ ≤ M := by
    rw [hMap]
    exact hB
  exact ⟨hs, exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_deriv_bound
    G φ axes m₀ T₀ S₀ b hb hS₀ bg₀ hbg₀ W₀ hBg₀ hDom₀ M hM hCurrent⟩

local notation "ξ" => S₀.fullBoundedValue b
local notation "ξ'" => C.tube.fullBoundedValue 0
local notation "χ₀" => mixedStageCompatibleCoreSpatialFeatureMap G axes m₀ T₀
local notation "χ'" => mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
local notation "M" => mixedStageCompatibleCoreSpatialFrameChange G φ axes m₀ (core u) T₀ C.frame ξ ξ'
local notation "M'" => mixedStageCompatibleCoreSpatialFrameChange G φ axes (core u) m₀ C.frame T₀ ξ' ξ

include hbg₀ hS₀ hDom₀ hBg₀ hb hMap in
/-- **Off-centre frame changes.** In the data of `FrameConjugacy`, both directions of the frame
change between the off-centre state `b` of `S₀` and the centre `0` of the retained tube `C.tube`
have smooth bounded value and first-jet symbols, with literal coefficient-domain membership of both
feature–coordinate pairs. -/
theorem mixedStageOffCentre_frameChange_memLp :
    (∀ z ∈ Floer.closedStrip,
      (χ₀ z, ξ z) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m₀) ∧
    (∀ z ∈ Floer.closedStrip,
      (χ' z, ξ' z) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u)) ∧
    (ContDiffOn ℝ ∞ M Floer.closedStrip ∧ MemLp M ∞ μ ∧ MemLp (stripFibreJetField M) ∞ μ) ∧
    (ContDiffOn ℝ ∞ M' Floer.closedStrip ∧ MemLp M' ∞ μ ∧ MemLp (stripFibreJetField M') ∞ μ) := by
  obtain ⟨hξ, hξB⟩ := mixedStageOffCentre_coordinateFirstJet_bound G φ axes m₀ u T₀ bg₀ hbg₀ S₀
    hS₀ W₀ hDom₀ hBg₀ b hb hMap C
  obtain ⟨K, hK, hDom, hRange⟩ :=
    exists_mixedStageCompatibleCoreSpatial_fullBoundedValue_compactDomain G φ axes m₀ T₀ S₀ b
      (S₀.core_subset_region hb) bg₀ hbg₀ W₀ hBg₀ hDom₀
  let K' : Set (RoundGraphSpatialFeature E × Fibre) :=
    range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame) ×ˢ {(0 : Fibre)}
  have hK' : IsCompact K' :=
    (isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame).continuous).prod
      isCompact_singleton
  obtain ⟨U', ρ, _, hρ, hU', hProduct⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) C.frame
  have hDom' : K' ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) := by
    rintro ⟨q, x⟩ ⟨hq, hx⟩
    have hEq : x = 0 := hx
    subst x
    exact hProduct ⟨hU' hq, mem_ball_self hρ⟩
  have hZero : ξ' = 0 := map_zero _
  have hRange' : MapsTo (fun z : Point ↦ (χ' z, ξ' z)) Floer.closedStrip K' := by
    intro z _
    rw [hZero]
    exact ⟨mem_range_self (stripParameter z.1, chordParameter z.2), mem_singleton _⟩
  have hξ' : ContDiffOn ℝ ∞ ξ' Floer.closedStrip := by
    rw [hZero]
    exact contDiff_const.contDiffOn
  have hξB' : ∃ c ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ ξ' Floer.closedStrip z‖ ≤ c := by
    refine ⟨0, le_rfl, fun z _ ↦ ?_⟩
    simp [hZero]
  exact ⟨fun _ hz ↦ hDom (hRange hz), fun _ hz ↦ hDom' (hRange' hz),
    mixedStageCompatibleCoreSpatialFrameChange_memLp G φ axes m₀ (core u) T₀ C.frame ξ ξ' hξ hξ'
      bg₀ C.background hbg₀ C.background_eq hK hK' hDom' hRange hRange' hξB hξB',
    mixedStageCompatibleCoreSpatialFrameChange_memLp G φ axes (core u) m₀ C.frame T₀ ξ' ξ hξ' hξ
      C.background bg₀ C.background_eq hbg₀ hK' hK hDom hRange' hRange hξB' hξB⟩

include hbg₀ hS₀ hDom₀ hBg₀ hb hMap in
/-- **Off-centre frame maps.** In the data of `FrameConjugacy`, the two frame changes are mutually
inverse bounded fibre maps between the moving trace planes of `S₀` and the retained planes
`C.planes`, preserving both boundary planes. -/
theorem exists_mixedStageOffCentre_frameMaps :
    ∃ forward : StripFibreMap (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀) C.planes,
    ∃ reverse : StripFibreMap C.planes (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀),
      forward.toFun = M ∧ reverse.toFun = M' ∧
      (∀ z ∈ Floer.closedStrip, ∀ x, reverse.toFun z (forward.toFun z x) = x) ∧
      (∀ z ∈ Floer.closedStrip, ∀ x, forward.toFun z (reverse.toFun z x) = x) := by
  obtain ⟨hDom, hDom', ⟨hSmooth, hValue, hJet⟩, ⟨hSmooth', hValue', hJetInv⟩⟩ :=
    mixedStageOffCentre_frameChange_memLp G φ axes m₀ u T₀ bg₀ hbg₀ S₀ hS₀ W₀ hDom₀ hBg₀ b hb
      hMap C
  have hδ : 0 ≤ δ := (realized_weight_pos C.chart C.realized).le
  have hbR := S₀.core_subset_region hb
  have hcR := C.tube.core_subset_region C.tube.zero_mem_core
  have hMap' : S₀.map b = C.tube.map 0 := hMap.trans C.map_zero.symm
  let forward : StripFibreMap (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀) C.planes :=
    { toFun := M
      smooth := hSmooth
      valueBound := hValue
      jetBound := hJet
      mapsPlanes := fun s ↦ ⟨fun x hx ↦
          mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube
            G φ axes m₀ (core u) T₀ C.frame S₀ C.tube hS₀ C.compactTube_eq b 0 hbR hcR hMap' hδ
            hDom' false s x hx,
        fun x hx ↦
          mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube
            G φ axes m₀ (core u) T₀ C.frame S₀ C.tube hS₀ C.compactTube_eq b 0 hbR hcR hMap' hδ
            hDom' true s x hx⟩ }
  let reverse : StripFibreMap C.planes (mixedStageCompatibleCoreSpatialPlanes G φ axes m₀ T₀) :=
    { toFun := M'
      smooth := hSmooth'
      valueBound := hValue'
      jetBound := hJetInv
      mapsPlanes := fun s ↦ ⟨fun x hx ↦
          mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube
            G φ axes (core u) m₀ C.frame T₀ C.tube S₀ C.compactTube_eq hS₀ 0 b hcR hbR hMap'.symm
            hδ hDom false s x hx,
        fun x hx ↦
          mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube
            G φ axes (core u) m₀ C.frame T₀ C.tube S₀ C.compactTube_eq hS₀ 0 b hcR hbR hMap'.symm
            hδ hDom true s x hx⟩ }
  refine ⟨forward, reverse, rfl, rfl, ?_, ?_⟩
  · intro z hz x
    exact mixedStageCompatibleCoreSpatialFrameChange_leftInverse G φ axes m₀ (core u) T₀ C.frame
      S₀ C.tube hS₀ C.compactTube_eq b 0 hbR hcR hMap' hz (hDom z hz) (hDom' z hz) x
  · intro z hz x
    exact mixedStageCompatibleCoreSpatialFrameChange_leftInverse G φ axes (core u) m₀ C.frame T₀
      C.tube S₀ C.compactTube_eq hS₀ 0 b hcR hbR hMap'.symm hz (hDom' z hz) (hDom z hz) x

end JainFirst.Unconditional.StageRegularity

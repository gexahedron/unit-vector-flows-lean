module

public import JainFirst.Pairwise.MixedStageSpatialTube
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageSpatialTube
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# The true open finite-feature domain for the actual mixed-stage fibres

The compact native centre determines an open injection and ambient-sphere
domain for the full coefficients, on a uniform ball of displacements.
-/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1750000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} {i o : mixedStageChord G (mixedStageRoundData axes) stage}
  (u : Strip (I := sphereProductModel (Dart E)) (mixedStageRoundData axes) i o)
  (T : StripProductTransport (chordFlowStraightenedMap
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

/-- The actual physical features from the compact map, in finite strip coordinates. -/
@[expose] def mixedStageSpatialFeatureMap (w : Point) : Features :=
  mixedStageSpatialFeatures G axes u T (stripParameter w.1, chordParameter w.2)

theorem mixedStageSpatialFeatureMap_time {w : Point} (hw : w ∈ closedStrip) :
    (mixedStageSpatialFeatureMap G axes u T w).1 = w.2 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hw)

theorem contDiffOn_mixedStageSpatialFeatureMap :
    ContDiffOn ℝ ∞ (mixedStageSpatialFeatureMap G axes u T) closedStrip := by
  let U := chordFlowStraightenedMap (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u
  let L : Ambient →L[ℝ] (D → Fin 3 → ℝ) := ContinuousLinearMap.pi fun d ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d)
  have hRaw : ContDiffOn ℝ ∞ (fun w : Point ↦ L (sphereProductInclusion D (stripMap U w))) closedStrip :=
    (L.contDiff.contMDiff.comp (sphereProductInclusion_contMDiff D)).comp_contMDiffOn
      (chordFlowStraightenedMap_smooth (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u) |>.contDiffOn
  have hMat := T.matrixMap_smooth
  refine (contDiff_snd.contDiffOn.prodMk (hRaw.prodMk hMat)).congr ?_
  intro w hw
  change ((chordParameter w.2 : ℝ),
    (L (sphereProductInclusion D (stripMap U w)),
      T.matrixMap (stripParameter w.1, chordParameter w.2))) = _
  rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hw)]

/-- The physical background jet, including the raw within-derivatives. -/
@[expose] def mixedStageSpatialJetAt (w : Point) : Jets :=
  let z := mixedStageSpatialFeatureMap G axes u T
  (z w, (fderivWithin ℝ z closedStrip w (1, 0), fderivWithin ℝ z closedStrip w (0, 1)))

/-- The actual open domain of the ambient structure and Gram inverse. -/
def mixedStageSpatialCoefficientDomain : Set (Features × Fibre) :=
  {b | Injective (fiberDerivative (mixedStageSpatialAmbient G φ axes u) b) ∧
    mixedStageSpatialAmbient G φ axes u b ∈ sphereProductAmbientOpen D}

theorem isOpen_mixedStageSpatialCoefficientDomain :
    IsOpen (mixedStageSpatialCoefficientDomain G φ axes u) := by
  refine ((isOpen_spatialGramDomain (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E))).preimage ?_).inter
      ((sphereProductAmbientOpen D).isOpen.preimage (contDiff_mixedStageSpatialAmbient G φ axes u).continuous)
  exact ((contDiff_infty_iff_fderiv.1 (contDiff_mixedStageSpatialAmbient G φ axes u)).2.clm_comp
    contDiff_const).continuous

/-- One open feature neighbourhood of the actual compact centre works
for every displacement in a single positive native ball. -/
theorem exists_mixedStageSpatialCoefficientDomain :
    ∃ (U : Set Features) (r : ℝ), IsOpen U ∧ 0 < r ∧
      range (mixedStageSpatialFeatures G axes u T) ⊆ U ∧
      U ×ˢ ball (0 : Fibre) r ⊆ mixedStageSpatialCoefficientDomain G φ axes u := by
  let K := range (mixedStageSpatialFeatures G axes u T)
  have hK : IsCompact K := isCompact_range (mixedStageSpatialFeatures G axes u T).continuous
  have hcenter : K ×ˢ {(0 : Fibre)} ⊆ mixedStageSpatialCoefficientDomain G φ axes u := by
    rintro ⟨z, v⟩ ⟨⟨q, rfl⟩, hv⟩
    have hzero : v = 0 := hv
    subst v
    refine ⟨mixedStageSpatialFiberDerivative_center_injective G φ axes u T q, ?_⟩
    rw [congrFun (mixedStageSpatialAmbient_eq_compactTube G φ axes u T q) 0]
    exact sphereProductInclusion_mem_ambientOpen D _
  obtain ⟨U, W, hU, hW, hKU, h0W, hprod⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_mixedStageSpatialCoefficientDomain G φ axes u) hcenter
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))
  exact ⟨U, r, hU, hr, hKU, fun _ hb ↦ hprod ⟨hb.1, hball hb.2⟩⟩

end JainFirst.Pairwise

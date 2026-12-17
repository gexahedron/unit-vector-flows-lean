module

public import JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import JainFirst.Floer.V4.PairExistence.SpatialGramInverse
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Finite features and open coefficient domain for a graph strip

The physical centre and frame form a compact parameter set. Open
injectivity and the sphere ambient neighbourhood give a single open
product domain for all displacements on a smaller tube.
-/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

/-- Time, the physical straightened position, and the true rotation frame. -/
abbrev RoundGraphSpatialFeature (E : Type) :=
  ℝ × ((Dart E → Fin 3 → ℝ) × (Dart E → Matrix (Fin 3) (Fin 3) ℝ))

/-- The background value followed by its two physical strip derivatives. -/
abbrev RoundGraphSpatialJetFeatures (E : Type) :=
  RoundGraphSpatialFeature E × (RoundGraphSpatialFeature E × RoundGraphSpatialFeature E)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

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
@[expose] def roundGraphSpatialFeatureMap (w : Point) : Features :=
  roundGraphSpatialFeatures G φ u T (stripParameter w.1, chordParameter w.2)

theorem roundGraphSpatialFeatureMap_time {w : Point} (hw : w ∈ closedStrip) :
    (roundGraphSpatialFeatureMap G φ u T w).1 = w.2 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one hw)

theorem contDiffOn_roundGraphSpatialFeatureMap :
    ContDiffOn ℝ ∞ (roundGraphSpatialFeatureMap G φ u T) closedStrip := by
  let U := heightGraphStripStraightenedMap G X Y φ u
  let L : Ambient →L[ℝ] (D → Fin 3 → ℝ) := ContinuousLinearMap.pi fun d ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Vec3) d)
  have hRaw : ContDiffOn ℝ ∞ (fun w : Point ↦ L (sphereProductInclusion D (stripMap U w))) closedStrip :=
    (L.contDiff.contMDiff.comp (sphereProductInclusion_contMDiff D)).comp_contMDiffOn
      (heightGraphStripStraightenedMap_smooth G X Y φ u) |>.contDiffOn
  have hMat := T.matrixMap_smooth
  refine (contDiff_snd.contDiffOn.prodMk (hRaw.prodMk hMat)).congr ?_
  intro w hw
  change ((chordParameter w.2 : ℝ),
    (L (sphereProductInclusion D (stripMap U w)),
      T.matrixMap (stripParameter w.1, chordParameter w.2))) = _
  rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hw)]

/-- The physical background jet, including the raw within-derivatives. -/
@[expose] def roundGraphSpatialJetAt (w : Point) : Jets :=
  let z := roundGraphSpatialFeatureMap G φ u T
  (z w, (fderivWithin ℝ z closedStrip w (1, 0), fderivWithin ℝ z closedStrip w (0, 1)))

/-- The actual open domain of the ambient structure and Gram inverse. -/
def roundGraphSpatialCoefficientDomain : Set (Features × Fibre) :=
  {b | Injective (fiberDerivative (roundGraphSpatialAmbient G φ u) b) ∧
    roundGraphSpatialAmbient G φ u b ∈ sphereProductAmbientOpen D}

/-- Hilbert coordinates used inside the Gram inverse, with the native
sup-norm model retained for the source and target of the inverse itself. -/
def roundGraphSpatialFibreHilbert :
    Fibre ≃L[ℝ] PiLp 2 (fun _ : D ↦ EuclideanSpace ℝ (Fin 2)) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm

def roundGraphSpatialAmbientHilbert : Ambient ≃L[ℝ] PiLp 2 (fun _ : D ↦ Vec3) :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm

theorem isOpen_roundGraphSpatialCoefficientDomain :
    IsOpen (roundGraphSpatialCoefficientDomain G φ u) := by
  refine ((isOpen_spatialGramDomain (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E))).preimage ?_).inter
      ((sphereProductAmbientOpen D).isOpen.preimage (contDiff_roundGraphSpatialAmbient G φ u).continuous)
  exact ((contDiff_infty_iff_fderiv.1 (contDiff_roundGraphSpatialAmbient G φ u)).2.clm_comp
    contDiff_const).continuous

/-- One open feature neighbourhood of the actual compact centre works
for every displacement in a single positive native ball. -/
theorem exists_roundGraphSpatialCoefficientDomain :
    ∃ (U : Set Features) (r : ℝ), IsOpen U ∧ 0 < r ∧
      range (roundGraphSpatialFeatures G φ u T) ⊆ U ∧
      U ×ˢ ball (0 : Fibre) r ⊆ roundGraphSpatialCoefficientDomain G φ u := by
  let K := range (roundGraphSpatialFeatures G φ u T)
  have hK : IsCompact K := isCompact_range (roundGraphSpatialFeatures G φ u T).continuous
  have hcenter : K ×ˢ {(0 : Fibre)} ⊆ roundGraphSpatialCoefficientDomain G φ u := by
    rintro ⟨z, v⟩ ⟨⟨q, rfl⟩, hv⟩
    have hzero : v = 0 := hv
    subst v
    refine ⟨roundGraphSpatialFiberDerivative_center_injective G φ u T q, ?_⟩
    rw [congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T q) 0]
    exact sphereProductInclusion_mem_ambientOpen D _
  obtain ⟨U, W, hU, hW, hKU, h0W, hprod⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_roundGraphSpatialCoefficientDomain G φ u) hcenter
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))
  exact ⟨U, r, hU, hr, hKU, fun _ hb ↦ hprod ⟨hb.1, hball hb.2⟩⟩

end JainFirst.Floer.V4

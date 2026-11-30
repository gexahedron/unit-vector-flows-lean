module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialStripTube
public import JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian

/-! The actual nonlinear fibres have a smooth finite-dimensional chord
chart reading on a genuine open set, including their compactified limits. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "SphereProduct" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Fin 3 → ℝ)
local notation "Rotation" => (D → Matrix (Fin 3) (Fin 3) ℝ)
local notation "Features" => (ℝ × (Raw × Rotation))
local notation "Input" => (Features × Fibre)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Adapted" => PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) SphereProduct Fibre ∞

variable (u : HeightGraphStripMap G X Y)

/-- This map agrees with the exact inverse flow on the full actual
spatial tube. Its arguments include the compact time, sphere and rotation
features of the given geometric centre. -/
@[expose] def roundGraphChordReadoutPoint
    (A : StripData (I := Iₛ) (sphereProductForm D)) (p : Input) : SphereProduct :=
  chordFlow A p.1.1 0 (sphereProductNormalize D (roundGraphSpatialAmbient G φ u p))

local notation "AmbientDomain" =>
  ((roundGraphSpatialAmbient G φ u) ⁻¹' (sphereProductAmbientOpen D : Set (D → Vec3)))

include G φ u in
theorem contMDiffOn_roundGraphChordReadoutPoint
    (A : StripData (I := Iₛ) (sphereProductForm D)) :
    ContMDiffOn 𝓘(ℝ,Input) Iₛ ∞ (roundGraphChordReadoutPoint G φ u A) AmbientDomain := by
  have ht : ContMDiff 𝓘(ℝ,Input) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : Input ↦ (p.1.1, (0 : ℝ))) :=
    (contDiff_fst.comp contDiff_fst).contMDiff.prodMk contMDiff_const
  have hx : ContMDiffOn 𝓘(ℝ,Input) Iₛ ∞
      (sphereProductNormalize D ∘ roundGraphSpatialAmbient G φ u) AmbientDomain :=
    (contMDiffOn_sphereProductNormalize D).comp
      (contDiff_roundGraphSpatialAmbient G φ u).contMDiff.contMDiffOn (fun _ h ↦ h)
  exact (chordFlow_contMDiff A (hσ).isNondegenerate).comp_contMDiffOn (ht.contMDiffOn.prodMk hx)

/-- The finite coordinate domain is open. Both the ambient normalization
and the common chord chart are valid at all points used in it. -/
@[expose] def roundGraphChordReadoutDomain
    (A : StripData (I := Iₛ) (sphereProductForm D)) (ψ : Adapted) : Set Input :=
  AmbientDomain ∩ (roundGraphChordReadoutPoint G φ u A) ⁻¹' ψ.source

theorem isOpen_roundGraphChordReadoutDomain
    (A : StripData (I := Iₛ) (sphereProductForm D)) (ψ : Adapted) :
    IsOpen (roundGraphChordReadoutDomain G φ u A ψ) :=
  (contMDiffOn_roundGraphChordReadoutPoint G φ u A).continuousOn.isOpen_inter_preimage
    ((sphereProductAmbientOpen D).isOpen.preimage (contDiff_roundGraphSpatialAmbient G φ u).continuous)
    ψ.open_source

@[expose] def roundGraphChordReadout
    (A : StripData (I := Iₛ) (sphereProductForm D)) (ψ : Adapted) : Input → Fibre :=
  ψ ∘ roundGraphChordReadoutPoint G φ u A

theorem contDiffOn_roundGraphChordReadout
    (A : StripData (I := Iₛ) (sphereProductForm D)) (ψ : Adapted) :
    ContDiffOn ℝ ∞ (roundGraphChordReadout G φ u A ψ) (roundGraphChordReadoutDomain G φ u A ψ) :=
  (ψ.contMDiffOn.comp ((contMDiffOn_roundGraphChordReadoutPoint G φ u A).mono inter_subset_left)
    inter_subset_right).contDiffOn

variable (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

theorem roundGraphChordReadoutPoint_features
    (A : StripData (I := Iₛ) (sphereProductForm D)) (q : Square) (x : Fibre) :
    roundGraphChordReadoutPoint G φ u A (roundGraphSpatialFeatures G φ u T q,x) =
      chordFlow A (q.2 : ℝ) 0 (roundGraphSpatialCompactTube G φ u T (q,x)) := by
  have h := congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T q) x
  change roundGraphSpatialAmbient G φ u (roundGraphSpatialFeatures G φ u T q,x) =
    sphereProductInclusion D (roundGraphSpatialCompactTube G φ u T (q,x)) at h
  unfold roundGraphChordReadoutPoint
  change chordFlow A (q.2 : ℝ) 0
    (sphereProductNormalize D (roundGraphSpatialAmbient G φ u (roundGraphSpatialFeatures G φ u T q,x))) = _
  rw [h,sphereProductNormalize_inclusion]

/-- The finite readout applies to the literal native tube, at every
displacement. This equality also identifies all fibre derivatives. -/
theorem roundGraphChordReadout_eq_actual
    (A : StripData (I := Iₛ) (sphereProductForm D)) (ψ : Adapted) {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := SphereProduct) δ (roundGraphSpatialPlanes G φ u T))
    (hS : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (z : ℝ × ℝ) (x : Fibre) :
    roundGraphChordReadout G φ u A ψ
      (roundGraphSpatialFeatures G φ u T (stripParameter z.1,chordParameter z.2),x) =
      (S.undoHamiltonian A (hσ).isNondegenerate).coordinateTube ψ (z,x) := by
  unfold roundGraphChordReadout SpatialStripTube.coordinateTube
  simp only [Function.comp_apply,roundGraphChordReadoutPoint_features]
  have hp := S.compactTube_pullback z x
  rw [hS] at hp
  exact congrArg (fun y : SphereProduct ↦ ψ (chordFlow A (chordParameter z.2 : ℝ) 0 y)) hp

end JainFirst.Floer.V4

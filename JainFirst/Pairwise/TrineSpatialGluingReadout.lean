module

public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Pairwise.TrineSpatialCompactTubeCentralFrame
public import JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian

/-!
# Finite chord readout of the original physical trine component tubes

The inverse Hamiltonian flow is applied to the original physical tube,
including its compactified end faces. All finite feature variables remain
visible. This is the coordinate readout needed to splice the two original
moving trace domains into a common chord chart.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Features" => TrineSpatialFeatures
local notation "Input" => (Features × Fibre)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞

variable (f : C(Square, P))

/-- This map agrees with the exact inverse flow on the full actual
spatial tube. Its arguments include the compact time, sphere and rotation
features of the given geometric centre. -/
@[expose] def trineGluingChordReadoutPoint
    (A : StripData trineProductForm) (p : Input) : P :=
  chordFlow A p.1.1 0 (trineSpatialNormalize (trineSpatialResidualAmbient f p))

local notation "AmbientDomain" =>
  ((trineSpatialResidualAmbient f) ⁻¹' (sphereProductAmbientOpen (Fin 3) : Set (Fin 3 → Vec3)))

include f in
theorem contMDiffOn_trineGluingChordReadoutPoint
    (A : StripData trineProductForm) :
    ContMDiffOn 𝓘(ℝ,Input) I₃ ∞ (trineGluingChordReadoutPoint f A) AmbientDomain := by
  have ht : ContMDiff 𝓘(ℝ,Input) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : Input ↦ (p.1.1, (0 : ℝ))) :=
    (contDiff_fst.comp contDiff_fst).contMDiff.prodMk contMDiff_const
  have hx : ContMDiffOn 𝓘(ℝ,Input) I₃ ∞
      (trineSpatialNormalize ∘ trineSpatialResidualAmbient f) AmbientDomain :=
    contMDiffOn_trineSpatialNormalize.comp
      (contDiff_trineSpatialResidualAmbient f).contMDiff.contMDiffOn (fun _ h ↦ h)
  exact (chordFlow_contMDiff A isSymplectic_trineProductForm.isNondegenerate).comp_contMDiffOn (ht.contMDiffOn.prodMk hx)

/-- The finite coordinate domain is open. Both the ambient normalization
and the common chord chart are valid at all points used in it. -/
@[expose] def trineGluingChordReadoutDomain
    (A : StripData trineProductForm) (ψ : Chart) : Set Input :=
  AmbientDomain ∩ (trineGluingChordReadoutPoint f A) ⁻¹' ψ.source

theorem isOpen_trineGluingChordReadoutDomain
    (A : StripData trineProductForm) (ψ : Chart) :
    IsOpen (trineGluingChordReadoutDomain f A ψ) :=
  (contMDiffOn_trineGluingChordReadoutPoint f A).continuousOn.isOpen_inter_preimage
    ((sphereProductAmbientOpen (Fin 3)).isOpen.preimage (contDiff_trineSpatialResidualAmbient f).continuous)
    ψ.open_source

@[expose] def trineGluingChordReadout
    (A : StripData trineProductForm) (ψ : Chart) : Input → Fibre :=
  ψ ∘ trineGluingChordReadoutPoint f A

theorem contDiffOn_trineGluingChordReadout
    (A : StripData trineProductForm) (ψ : Chart) :
    ContDiffOn ℝ ∞ (trineGluingChordReadout f A ψ) (trineGluingChordReadoutDomain f A ψ) :=
  (ψ.contMDiffOn.comp ((contMDiffOn_trineGluingChordReadoutPoint f A).mono inter_subset_left)
    inter_subset_right).contDiffOn

variable (T : StripProductTransport (trineSpatialIndexedMap f))

theorem trineGluingChordReadoutPoint_features
    (A : StripData trineProductForm) (q : Square) (x : Fibre) :
    trineGluingChordReadoutPoint f A (trineSpatialFeatures f T q,x) =
      chordFlow A (q.2 : ℝ) 0 (trineSpatialCompactTube f T (q,x)) := by
  have h := trineSpatialResidualAmbient_eq_compactTube f T q x
  change trineSpatialResidualAmbient f (trineSpatialFeatures f T q,x) =
    trineSpatialInclusion (trineSpatialCompactTube f T (q,x)) at h
  unfold trineGluingChordReadoutPoint
  change chordFlow A (q.2 : ℝ) 0
    (trineSpatialNormalize (trineSpatialResidualAmbient f (trineSpatialFeatures f T q,x))) = _
  rw [h,trineSpatialNormalize_inclusion]

/-- The finite readout applies to the literal native tube, at every
displacement. This equality also identifies all fibre derivatives. -/
theorem trineGluingChordReadout_eq_actual
    (A : StripData trineProductForm) (ψ : Chart) {δ : ℝ}
    (hEdge : ∀ side s, f (trineSpatialEdge side s) ∈ (trineArcBrane side).support)
    (S : SpatialStripTube I₃ (M := P) δ (trineSpatialPlanes f T hEdge))
    (hS : S.compactTube = trineSpatialCompactTube f T)
    (z : ℝ × ℝ) (x : Fibre) :
    trineGluingChordReadout f A ψ
      (trineSpatialFeatures f T (stripParameter z.1,chordParameter z.2),x) =
      (S.undoHamiltonian A isSymplectic_trineProductForm.isNondegenerate).coordinateTube ψ (z,x) := by
  unfold trineGluingChordReadout SpatialStripTube.coordinateTube
  simp only [Function.comp_apply,trineGluingChordReadoutPoint_features]
  have hp := S.compactTube_pullback z x
  rw [hS] at hp
  exact congrArg (fun y : P ↦ ψ (chordFlow A (chordParameter z.2 : ℝ) 0 y)) hp


end JainFirst.Pairwise.TrineAmbient

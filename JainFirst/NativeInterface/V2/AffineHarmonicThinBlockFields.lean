module

public import JainFirst.NativeInterface.V2.AffineHarmonicThinPullbacks
public import JainFirst.NativeInterface.V2.AffineHarmonicThinMasks
public import JainFirst.Floer.ConsecutiveBlockHamiltonians
public import JainFirst.Floer.ConsecutiveBlockStructures
import all JainFirst.NativeInterface.V2.AffineHarmonicThinPullbacks
import all JainFirst.NativeInterface.V2.AffineHarmonicThinMasks
import all JainFirst.NativeInterface.V2.AffineHarmonicThinLocations
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.ConsecutiveBlockStructures
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.SewingPatchCompactRegions
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.AffineBodyCompressionWithRadii

/-! Exact thin agreement for the literal common consecutive-block
Hamiltonian and compatible structure on the harmonic centered atlas. -/

open Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (T : DomainTree O) (hT : T.Valid) (P : O → O → StripData form) (h₀ : form.Compatible J₀)
  (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)

local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "q" => T.affineHarmonicBodyCompressedParameters hT p
local notation "hq" => T.affineBodyCompressedParametersWith_positive hT R p hp
local notation "d" => T.bodyDomains hT (Prod.snd q)
local notation "D" => Subtype.val (T.affineNormalizedBodyParent hT q)
local notation "X" => T.affineParentLabels hT T.bodyCount
local notation "C" => T.affineNormalizedCenteredSewingPatch hT
local notation "L" => T.affineNormalizedHarmonicCollar hT p hp

variable (S : ∀ v : Fin (T.edges+1), PolygonData
    (T.bodyDomains hT ((T.affineHarmonicBodyCompressedParameters hT p).2) v) form)

include hp in
set_option maxHeartbeats 3000000 in
/-- The actual global block coefficients restrict to the selected body
coefficients at every thin point, with the derivative used in the literal
positive sewing pullback. -/
theorem affineNormalizedHarmonicThin_blockFields
    (hK : ∀ v : Fin (T.edges+1), (R q.2 v).HamiltonianPlateaus (S v)
      (fun i ↦ P (T.punctureLabels v i).1 (T.punctureLabels v i).2))
    (hJ : ∀ v : Fin (T.edges+1), (R q.2 v).StructurePlateaus (S v)
      (fun i ↦ P (T.punctureLabels v i).1 (T.punctureLabels v i).2))
    (v : Fin (T.edges+1)) {z : ℂ}
    (hz : (p,z) ∈ (C v).thin) :
    (∀ x w, blockHamiltonianForm P X D ((C v).embed p z) x
      (fderivWithin ℝ ((C v).embed p) ((C v).componentDomain p).surface z w) = (S v).hamiltonianForm z x w) ∧
    blockStructure P X h₀ D ((C v).embed p z) = (S v).complexStructure z := by
  let C₀ := C v
  let y := C₀.embed p z
  let ℘ (a : O × O) := P a.1 a.2
  have hzR : (p,z) ∈ C₀.region := hz.1
  have hGeom := T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v p hp
  have hzS : z ∈ (C₀.componentDomain p).surface := hGeom.2.2.1 hzR
  have hy : y ∈ (D).surface := hGeom.2.2.2 hzR
  obtain ⟨e,hL,hK',hJ'⟩ := T.affineNormalizedHarmonicThin_profile hT p hp ℘ S hK hJ v hz
  let B := (L e).blockInterval
  have hFirst : B.first = (L e).first := rfl
  have hPair : blockPairData P X B = ℘ ((L e).orderedLabels X) := rfl
  have hOne : blockMask (finiteCoordinate D) B (outputHalfPlaneCoordinate D y) = 1 :=
    T.affineNormalizedHarmonicCollar_blockMask_eq_one hT p hp e hy hL
  have hNZ : blockMask (finiteCoordinate D) B (outputHalfPlaneCoordinate D y) ≠ 0 := by
    rw [hOne]
    exact one_ne_zero
  have hZero (K : ConsecutiveMarkBlock T.sewnArity) (h : K ≠ B) :
      blockMask (finiteCoordinate D) K (outputHalfPlaneCoordinate D y) = 0 :=
    blockMask_eq_zero_of_ne_active (coordinate_strictMono D) (outputHalfPlaneCoordinate_ne_mark D hy) h.symm hNZ
  have hOp := T.affineNormalizedCenteredSewingPatchWith_region_open hT R
    ((harmonicCenteredRadiiProfile O).regular T hT) v
  let G := T.affineNormalizedBodyGauge hT v q hq
  have hDeriv := C₀.embed_fderivWithin_eq_of_gauge hOp p hzS hzR G
    (T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v p hp)
  refine ⟨fun x w ↦ ?_,?_⟩
  · rw [blockHamiltonianForm_eq_neck P X D B y x hOne hZero,hDeriv,hPair,hFirst]
    exact congrArg (fun Q : ℂ →L[ℝ] ℝ ↦ Q w) (hK' x)
  · have hNeck := blockStructure_eq_neck P X h₀ D hy B hOne
    rw [hPair,hFirst] at hNeck
    exact hNeck.trans hJ'.symm

end JainFirst.NativeInterface.V2.DomainTree

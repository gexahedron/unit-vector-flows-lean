module

public import JainFirst.Pairwise.TrineSpatialGluingFixedWeightProjection
public import JainFirst.Pairwise.TrineSpatialIndexHeightNativePair
import all JainFirst.Pairwise.TrineSpatialIndexHeightNativePair
import all JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
import all JainFirst.Native.StripAnalysis.StripCanonicalCompatibleFrame

/-!
# Directional Fredholmness of the actual normalized height model

The certified strip and its chosen physical height readout supply the
smooth moving trace projections and their true exponential limits. The
only spectral inputs are the two signed weights at those literal ends.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "Pt" => ℝ × ℝ
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "tail" out:max => (ite (out = true) (atBot : Filter ℝ) atTop)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (k : Bool → Bool × Bool) (R : TrineSpatialHeightModelReadout u T k)

local notation "A" => trineSpatialIndexNativeNormalizedFrame u.map T R.frame
local notation "Qend" => trineSpatialIndexNormalizedLimitPlanes u.map T A (trineMaslovStripSupport u)

/-- The literal normalized model at a fixed directional shift is Fredholm
whenever the actual asymptotic operators at both signed weights are
invertible. Neither the interval nor the parameter is selected from a
strip-dependent Fredholm neighbourhood. -/
theorem trineSpatial_heightModel_directional_fredholm
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (hTrans : ∀ out, Disjoint (Qend out false) (Qend out true))
    (a : ℝ)
    (hInv : ∀ out,
      (stripConstantPrincipal (stripEuclideanPrincipal 3)
        |a| (fun j _ ↦ Qend out j) 4).IsInvertible ∧
      (stripConstantPrincipal (stripEuclideanPrincipal 3)
        (-|a|) (fun j _ ↦ Qend out j) 4).IsInvertible) :
    (stripJetOperator 0 (trineSpatialHeightImagePlanes u T R.frame) 4
      (stripDirectionalSymbol (constantStripJetSymbol (stripEuclideanPrincipal 3)) a)).IsFredholm := by
  let form := trineSpatialEuclideanForm u.map T D
  have hform := trineSpatialEuclideanForm_apply u.map T D
  have hAω := trineSpatialIndexNativeNormalizedFrame_area_of_model
    u.map T R.frame form hform R.area
  have hS : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout u.map T A) Floer.closedStrip := by
    refine R.smooth.congr fun z _ ↦ ?_
    change (trineMaslovSpatialReadout u.map T A
      (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap = _
    rw [trineMaslovSpatialReadout_nativeNormalizedFrame]
  have hE (out j : Bool) : ∀ᶠ s in tail out,
      trineMaslovSpatialReadout u.map T A (stripParameter s, edge j) =
        trineMaslovSpatialReadout u.map T A (side out, edge j) := by
    simpa only [trineMaslovSpatialReadout_nativeNormalizedFrame] using R.boundaryPlateau out j
  obtain ⟨hP, hTail⟩ := trineSpatial_actualNormalizedProjectionData u T A hCert hγ hDecay
    (fun out ↦ globalArcEndPoint (k out).1 (k out).2) ha hS hE
  rw [← R.planes_eq_heightImagePlanes]
  exact trineSpatial_isFredholm_directional_of_projectionDecay_and_endInverses
    form (AlmostComplexStructure.ofComplexModule H)
    (trineMaslovStandard_compatible form hform)
    (fun x y ↦ (euclidean_compatible_metric form hform x y).symm)
    R.planes (fun d j ↦ Qend (!d) j)
    (trineMaslovNormalizedPlanes_lagrangian u.map T A (trineMaslovStripSupport u) form hAω)
    (fun d j ↦ trineSpatialIndexNormalizedLimitPlanes_lagrangian u.map T A
      (trineMaslovStripSupport u) form hAω (!d) j)
    hP (fun d ↦ hTrans (!d)) hγ hTail a (fun d ↦ hInv (!d))

end JainFirst.Pairwise.TrineAmbient

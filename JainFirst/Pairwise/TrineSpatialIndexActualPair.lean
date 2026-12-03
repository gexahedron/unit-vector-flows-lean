module

public import JainFirst.Pairwise.TrineSpatialIndexProjectionAttachment
public import JainFirst.Pairwise.TrineSpatialIndexLimitPlaneGeometry
public import JainFirst.Pairwise.TrineSpatialIndexFromProjections
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame

/-!
# The relative index of the actual normalized same-ended trine pair

For the true native maps the moving trace projectors, their C¹ decay, the
common limiting boundary planes, and both Fredholm assertions are derived.
The remaining analytic data are the actual normalized readouts (with
their physical end plateaux) and invertibility of the transverse physical
end operators. No index comparison or projector estimate is assumed.
-/

public noncomputable section

open Complex Filter Manifold TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "Pt" => ℝ × ℝ
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "outTail" out:max => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "tail" d:max => (ite (d = true) (atTop : Filter ℝ) atBot)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u v : Strip D input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (S : StripProductTransport (trineSpatialIndexedMap v.map))
  (A : ∀ q : Q, TangentSpace I₃ (u.map q) ≃L[ℝ] H)
  (B : ∀ q : Q, TangentSpace I₃ (v.map q) ≃L[ℝ] H)

local notation "E₀" => trineMaslovSpatialReadout u.map T A
local notation "E₁" => trineMaslovSpatialReadout v.map S B
local notation "PL" => trineMaslovNormalizedPlanes u.map T A (trineMaslovStripSupport u)
local notation "QL" => trineMaslovNormalizedPlanes v.map S B (trineMaslovStripSupport v)
local notation "Q₀" => trineSpatialIndexNormalizedLimitPlanes u.map T A (trineMaslovStripSupport u)
local notation "Q₁" => trineSpatialIndexNormalizedLimitPlanes v.map S B (trineMaslovStripSupport v)

/-- Exact Fredholm index difference on the genuine normalized moving-plane
domains, for same-ended strips with an actual common normalized end readout. -/
theorem trineSpatial_actualPair_normalizedIndexDifference
    (hCert₀ : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (hCert₁ : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix)
    {γ₀ γ₁ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hDecay₀ : ExponentialChordAsymptotics D u γ₀) (hDecay₁ : ExponentialChordAsymptotics D v γ₁)
    (a : Bool → TrineProduct) (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (hAc : Continuous fun q ↦ (E₀ q : Fibre →L[ℝ] H))
    (hBc : Continuous fun q ↦ (E₁ q : Fibre →L[ℝ] H))
    (hE₀c : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout u.map T A) Floer.closedStrip)
    (hE₁c : ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout v.map S B) Floer.closedStrip)
    (hE₀end : ∀ (out j : Bool), ∀ᶠ s in outTail out, E₀ (stripParameter s, edge j) = E₀ (side out, edge j))
    (hE₁end : ∀ (out j : Bool), ∀ᶠ s in outTail out, E₁ (stripParameter s, edge j) = E₁ (side out, edge j))
    (hAB : ∀ (out : Bool) (t : I) (x : Fibre), A (side out, t) x = B (side out, t) x)
    (form : SymplecticForm H) (hform : ∀ x y, (inner ℂ x y).im = form x y)
    (hAω : ∀ q x y, form (A q x) (A q y) = trineProductForm.eval₂ (u.map q) x y)
    (hBω : ∀ q x y, form (B q x) (B q y) = trineProductForm.eval₂ (v.map q) x y)
    {δ κ : ℝ}
    (hδ : 0 ≤ δ) (hδκ : δ < κ)
    (hTrans : ∀ out, Disjoint (Q₀ out false) (Q₀ out true))
    (hInv : ∀ (out : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ Q₀ out j) 4).IsInvertible) :
    (stripConstantPrincipal (stripEuclideanPrincipal 3) δ PL 4).IsFredholm ∧
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ QL 4).IsFredholm ∧
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ PL 4).index -
        (stripConstantPrincipal (stripEuclideanPrincipal 3) δ QL 4).index =
        trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) := by
  obtain ⟨hP₀, hTail₀⟩ := trineSpatial_actualNormalizedProjectionData u T A hCert₀ hγ₀ hDecay₀ a ha hE₀c hE₀end
  obtain ⟨hP₁, hTail₁⟩ := trineSpatial_actualNormalizedProjectionData v S B hCert₁ hγ₁ hDecay₁ a ha hE₁c hE₁end
  have hQ (out j : Bool) : Q₀ out j = Q₁ out j :=
    trineSpatialIndexNormalizedLimitPlanes_eq_of_commonReadout u v T S A B hAB out j
  have hAB' (d : Bool) (t : I) (x : Fibre) : A (edge d, t) x = B (edge d, t) x := by
    cases d
    · exact hAB true t x
    · exact hAB false t x
  have hT₁ (j d : Bool) : ∃ C ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(QL j s).starProjection - (Q₀ (!d) j).starProjection‖ +
      ‖deriv (fun r ↦ (QL j r).starProjection) s‖ ≤ C * Real.exp (-γ₁ * |s|) := by
    rw [hQ (!d) j]
    exact hTail₁ j d
  exact trineSpatial_commonIndex_eq_nativeClosedDeterminantMaslov_of_projectionDecay
    u v T S A B hAc hBc form hform hAω hBω hAB' (fun d j ↦ Q₀ (!d) j)
    (fun d j ↦ trineSpatialIndexNormalizedLimitPlanes_lagrangian u.map T A
      (trineMaslovStripSupport u) form hAω (!d) j)
    (fun d ↦ hTrans (!d)) hδ hδκ (fun d ↦ hInv (!d))
    hγ₀ hγ₁ hP₀ hP₁ hTail₀ hT₁

end JainFirst.Pairwise.TrineAmbient

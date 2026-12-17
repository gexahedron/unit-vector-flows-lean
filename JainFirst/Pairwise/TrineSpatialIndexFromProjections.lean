module

public import JainFirst.Pairwise.TrineSpatialIndexFredholm
public import JainFirst.Pairwise.TrineSpatialIndexRelative
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame

/-!
# Projection-decay criterion for the native normalized relative integer

Both model Fredholm assertions are proved rather than assumed. The precise
remaining inputs from a spatial realization are the normalized tangent
readouts, the smooth actual trace projections and their exponential limits,
and the actual transverse end inverses. The native nonlinear operator is a
separate weighted change-of-frame attachment.
-/

public noncomputable section

open Complex Filter Manifold TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Q" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "edge" d:max => (ite (d = true) chordFinish chordStart : ChordInterval)
local notation "tail" d:max => (ite (d = true) (atTop : Filter ℝ) atBot)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

variable {D : StripData trineProductForm} {a b : HamiltonianChord D globalTrine globalEquators}
  (u v : Strip D a b)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (S : StripProductTransport (trineSpatialIndexedMap v.map))
  (A : ∀ q : Q, TangentSpace I₃ (u.map q) ≃L[ℝ] H)
  (B : ∀ q : Q, TangentSpace I₃ (v.map q) ≃L[ℝ] H)
  (hAc : Continuous fun q ↦ (A q).toContinuousLinearMap.comp (trineSpatialCenterFrame u.map T q).toContinuousLinearMap)
  (hBc : Continuous fun q ↦ (B q).toContinuousLinearMap.comp (trineSpatialCenterFrame v.map S q).toContinuousLinearMap)
  (form : SymplecticForm H) (hform : ∀ x y, (inner ℂ x y).im = form x y)
  (hAω : ∀ q x y, form (A q x) (A q y) = trineProductForm.eval₂ (u.map q) x y)
  (hBω : ∀ q x y, form (B q x) (B q y) = trineProductForm.eval₂ (v.map q) x y)
  (hAB : ∀ (d : Bool) (t : I) (x : Fibre), A (edge d, t) x = B (edge d, t) x)

local notation "PL" => trineMaslovNormalizedPlanes u.map T A (trineMaslovStripSupport u)
local notation "QL" => trineMaslovNormalizedPlanes v.map S B (trineMaslovStripSupport v)

include hAc hBc hform hAω hBω hAB in
/-- The two genuine normalized model operators are Fredholm and their index
difference is exactly the native determinant Maslov integer. Only moving-plane
projection estimates and the actual transverse end inverses are required. -/
theorem trineSpatial_commonIndex_eq_nativeClosedDeterminantMaslov_of_projectionDecay
    (endPlanes : Bool → Bool → Submodule ℝ H) {δ κ κ₀ κ₁ : ℝ}
    (hLag : ∀ d j, form.IsLagrangian (endPlanes d j))
    (hTrans : ∀ d, Disjoint (endPlanes d false) (endPlanes d true))
    (hδ : 0 ≤ δ) (hδκ : δ < κ)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ endPlanes d j) 4).IsInvertible)
    (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (hProj₀ : ∀ j, ContDiff ℝ ∞ (fun s ↦ (PL j s).starProjection))
    (hProj₁ : ∀ j, ContDiff ℝ ∞ (fun s ↦ (QL j s).starProjection))
    (hTail₀ : ∀ j d, ∃ M ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(PL j s).starProjection - (endPlanes d j).starProjection‖ +
      ‖deriv (fun r ↦ (PL j r).starProjection) s‖ ≤ M * Real.exp (-κ₀ * |s|))
    (hTail₁ : ∀ j d, ∃ M ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(QL j s).starProjection - (endPlanes d j).starProjection‖ +
      ‖deriv (fun r ↦ (QL j r).starProjection) s‖ ≤ M * Real.exp (-κ₁ * |s|)) :
    (stripConstantPrincipal (stripEuclideanPrincipal 3) δ PL 4).IsFredholm ∧
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ QL 4).IsFredholm ∧
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ PL 4).index -
        (stripConstantPrincipal (stripEuclideanPrincipal 3) δ QL 4).index =
        trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) := by
  have hI (d : Bool) :
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ (fun j _ ↦ endPlanes d j) 4).IsInvertible :=
    hInv d δ ((abs_of_nonneg hδ).symm ▸ hδκ)
  let M₀ := trineSpatial_euclideanEndModel_of_projectionDecay_and_endInverses (n := 2) form hform
    PL endPlanes (trineMaslovNormalizedPlanes_lagrangian u.map T A (trineMaslovStripSupport u) form hAω)
    hLag hProj₀ hTrans κ₀ hκ₀ hTail₀ δ hδ hI
  let M₁ := trineSpatial_euclideanEndModel_of_projectionDecay_and_endInverses (n := 2) form hform
    QL endPlanes (trineMaslovNormalizedPlanes_lagrangian v.map S B (trineMaslovStripSupport v) form hBω)
    hLag hProj₁ hTrans κ₁ hκ₁ hTail₁ δ hδ hI
  exact ⟨M₀.fredholm, M₁.fredholm,
    trineSpatial_commonIndex_eq_nativeClosedDeterminantMaslov_of_endModels u v T S A B
      hAc hBc form hform hAω hBω hAB M₀ M₁ hLag hTrans hδ hδκ hInv⟩

end JainFirst.Pairwise.TrineAmbient

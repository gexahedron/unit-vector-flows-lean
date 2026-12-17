module

public import JainFirst.Pairwise.TrineSpatialIndexBoundaryFrames
public import JainFirst.Pairwise.TrineSpatialMaslovWinding
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame

/-!
# Exact common-end relative index for realized normalized trine operators

On the exact normalized trace domains, the already-specified same-circle
constant-principal operators compute the Maslov integer of the literal pair
of native strip classes. The analytic input is a realized end model with
smooth projection decay and Fredholmness, and a common invertible weight
window, not a postulated winding or relative-index equality.
-/

public noncomputable section

open Complex Manifold TauCeti
open scoped ENNReal Manifold unitInterval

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
/-- The measured relative index of two realized normalized trine operators
is the exact native closed Maslov integer. This uses the actual common end
planes and invertible end operators, with no restriction on the Hamiltonian
or the compatible structure in the interior. -/
theorem trineSpatial_commonIndex_eq_nativeClosedDeterminantMaslov_of_endModels
    {endPlanes : Bool → Bool → Submodule ℝ H} {δ κ : ℝ}
    (M₀ : StripEuclideanEndModel form δ PL endPlanes)
    (M₁ : StripEuclideanEndModel form δ QL endPlanes)
    (hLag : ∀ d j, form.IsLagrangian (endPlanes d j))
    (hTrans : ∀ d, Disjoint (endPlanes d false) (endPlanes d true))
    (hδ : 0 ≤ δ) (hδκ : δ < κ)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ endPlanes d j) 4).IsInvertible) :
    (stripConstantPrincipal (stripEuclideanPrincipal 3) δ PL 4).index -
      (stripConstantPrincipal (stripEuclideanPrincipal 3) δ QL 4).index =
      trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) := by
  obtain ⟨E₀, E₁, Γ, hE₀c, hE₁c, hE₀, hE₁, hE₀Q, hE₁Q, hΓ, hIndex⟩ :=
    exists_trineSpatial_indexBoundaryFrames (n := 2) form hform M₀ M₁ hLag hTrans hδ hδκ hInv
  exact hIndex.trans (trineMaslovBoundaryDegree_eq_nativeClosedDeterminantMaslov
    u v T S A B hAc hBc form hform hAω hBω hAB E₀ E₁ hE₀c hE₁c hE₀ hE₁
    (fun d j ↦ (hE₀Q d j).trans (hE₁Q d j).symm) Γ hΓ)

end JainFirst.Pairwise.TrineAmbient

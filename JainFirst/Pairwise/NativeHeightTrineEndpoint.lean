module

public import JainFirst.Pairwise.NativeHeightTrineSelected
public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Pairwise.TrineLabelManifolds

/-!
# Actual lower native disc endpoints on the same height datum

The standalone completed trine endpoint and the original lower strip brane
have the same actual TrineLevel carrier, model, intrinsic atlas and physical
embedding. Their equality is proved before transferring any endpoint
clause. The original determinant index agrees on every full relative class,
and the frozen time-zero structure is that of the same retained F.data a.
No brane, chart, Fredholm, regularity, evaluation or finite-fibre equality
is supplied as an assumption. Product endpoints and gluing remain separate.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.Pairwise.NativeHeightTrine

open JainFirst.Analysis Floer Floer.V4 TrineAmbient NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

/-- The endpoint brane is the original lower strip brane, with the
same carrier, actual intrinsic charts and physical embedding. -/
theorem endpointBrane_eq : roundTrineEndpointBrane = trineArcBrane false := by
  rfl

/-- The existing endpoint index is the genuine original determinant on
every full integral lower boundary class. -/
theorem endpointMaslov_eq_native :
    (fun B : DiscClass globalTrine ↦ trineRelativeMaslov B) =
      trineNativeBoundaryMaslov false := by
  funext B
  exact (trineNativeBoundaryMaslov_trine B).symm

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Complete analytic endpoint acceptance for every true-native lower
round fibre, using the literal original lower strip brane. -/
theorem roundEndpointAcceptance (hq : 2 < q) (p : globalTrine) :
    DiscEndpointAcceptance (L := globalTrine) (trineArcBrane false)
      triangleProductStructure (trineNativeBoundaryMaslov false) p (q : ℝ≥0∞) := by
  rw [← endpointBrane_eq, ← endpointMaslov_eq_native]
  exact roundTrineDiscEndpointAcceptance hq p

/-- The same actual datum supplies its own frozen lower endpoint structure. -/
theorem frozenEndpointAcceptance (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (hq : 2 < q) (p : globalTrine) :
    DiscEndpointAcceptance (L := globalTrine) (trineArcBrane false)
      (D.complexStructure.freezeSmooth 0) (trineNativeBoundaryMaslov false) p (q : ℝ≥0∞) := by
  have hJ : D.complexStructure.freezeSmooth 0 = triangleProductStructure := by
    simpa using trineHeightBoundaryFreeze_eq_round D hBoundary false
  rw [hJ]
  exact roundEndpointAcceptance hq p

/-- The retained F and a have complete true-native lower analytic
endpoints at every original physical boundary evaluation point. -/
theorem selectedEndpointAcceptance {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters) (hq : 2 < q) (p : globalTrine) :
    DiscEndpointAcceptance (L := globalTrine) (trineArcBrane false)
      ((F.data a).complexStructure.freezeSmooth 0) (trineNativeBoundaryMaslov false)
      p (q : ℝ≥0∞) :=
  frozenEndpointAcceptance (F.data a) (F.roundBoundary a) hq p

end JainFirst.Pairwise.NativeHeightTrine

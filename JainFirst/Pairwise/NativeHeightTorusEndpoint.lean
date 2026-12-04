module

public import JainFirst.Pairwise.NativeHeightTorusSelected
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleAcceptance
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleGeometry
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Pairwise.TrineHeightCriticalDiscClasses

/-!
# Actual native torus disc endpoints for the same selected height datum

The existing completed endpoint construction uses the same literal nested
equator, its actual `trineArcBrane true` and its original intrinsic atlas.
Its relative class map is the already constructed native coordinate map,
so its Maslov function is the genuine original determinant winding.
The proved time-boundary equality then attaches those complete endpoints
to the actual frozen structure of the same `F.data a`.

No completed chart, Fredholm, regularity, evaluation or finite-fibre
certificate is supplied as a hypothesis.  Gluing remains separate.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.Pairwise.NativeHeightTorus

open JainFirst.Analysis
open Floer Floer.V4 TrineAmbient Native.Slice.Block NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxErrors 1

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The complete endpoint construction reads the same integral relative
class through the same actual inverse coordinate pair map. -/
theorem endpointPreimageClass_eq (B : DiscClass globalEquators) :
    roundTorusMovingHemisphereDiscTuplePreimageClass B =
      trineNativeEquatorClassEquiv B := by
  let e := TrineReindex.coordinateDiffeomorph
  let hmem := roundDisc_ham_inverseMem e roundTorusMovingHemisphereDiscTuple_mem
  have hp : (TopPair.ofSubsetIso e.symm.toHomeomorph hmem).hom =
      trineEquatorRoundPair := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro p
    rfl
  change TopPair.singularHomologyMap (TopPair.ofSubsetIso e.symm.toHomeomorph hmem).hom Zₘ 2 B =
    TopPair.singularHomologyMap trineEquatorRoundPair Zₘ 2 B
  rw [hp]

/-- The endpoint construction's Maslov is the original actual determinant
winding on every full integral relative class. -/
theorem endpointMaslov_eq_native :
    roundTorusMovingHemisphereDiscGlobalEquatorMaslov = trineNativeBoundaryMaslov true := by
  funext B
  rw [roundTorusMovingHemisphereDiscGlobalEquatorMaslov, endpointPreimageClass_eq,
    trineNativeBoundaryMaslov_equator]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Every original native Maslov-two round torus fibre has the already
constructed complete analytic endpoint with the actual native brane. -/
theorem roundEndpointAcceptance (hq : 2 < q) (p : globalEquators) :
    DiscEndpointAcceptance (L := globalEquators) (trineArcBrane true)
      triangleProductStructure (trineNativeBoundaryMaslov true) p (q : ℝ≥0∞) := by
  rw [← endpointMaslov_eq_native]
  exact roundTorusMovingHemisphereDiscEndpointAcceptance_globalEquators hq p

/-- These complete original endpoints belong to the actual time-one
structure of the same datum having the prescribed round boundary values. -/
theorem frozenEndpointAcceptance (D : StripData trineProductForm)
    (hBoundary : ∀ side : Bool, ∀ p : TrineProduct,
      D.complexStructure.tangentEndomorphism ((if side then 1 else 0), p) =
        triangleProductStructure.toEndomorphism p) (hq : 2 < q) (p : globalEquators) :
    DiscEndpointAcceptance (L := globalEquators) (trineArcBrane true)
      (D.complexStructure.freezeSmooth 1) (trineNativeBoundaryMaslov true) p (q : ℝ≥0∞) := by
  have hJ : D.complexStructure.freezeSmooth 1 = triangleProductStructure := by
    simpa using trineHeightBoundaryFreeze_eq_round D hBoundary true
  rw [hJ]
  exact roundEndpointAcceptance hq p

/-- The fixed selected family and parameter have complete true-native
upper disc endpoints at every original boundary evaluation point. -/
theorem selectedEndpointAcceptance {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (a : HilbertParameters) (hq : 2 < q) (p : globalEquators) :
    DiscEndpointAcceptance (L := globalEquators) (trineArcBrane true)
      ((F.data a).complexStructure.freezeSmooth 1) (trineNativeBoundaryMaslov true)
      p (q : ℝ≥0∞) :=
  frozenEndpointAcceptance (F.data a) (F.roundBoundary a) hq p

end JainFirst.Pairwise.NativeHeightTorus

module

public import JainFirst.Pairwise.TrineNativeAreaRestrictions
public import JainFirst.Pairwise.NativeTorusPoleDegrees
public import JainFirst.Pairwise.TrineGlobalCoefficients
import all JainFirst.Pairwise.TrineNativeAreaRestrictions
import all JainFirst.EquatorRelativeArea
import all JainFirst.EquatorDisc
import all TauCeti.Topology.Category.TopPair

/-!
# Area of the native torus degree vector

The native pole intersections are the actual hemisphere degrees after the
round sphere identification. Their sum therefore gives the relative area
of the literal product equator. The comparison preserves the ambient map
and uses the two existing area normalizations, without a new presentation
of relative homology.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "𝔛" => TopCat.of TrineProduct

/-- The two established descriptions of the equator label are compared by
the identity on the ambient sphere product. -/
def nativeTorusToGlobalPair :
    nativeTorusPair ⟶ TopPair.ofSubset (X := 𝔛) globalEquators :=
  TopPair.ofSubsetMap (𝟙 𝔛) (fun _ hp ↦ by
    rw [globalEquators_eq_nativeLabels]
    exact hp)

private theorem roundCirclePairIso_inv_readout (p : UnitSphere) :
    OnePoint.homeomorphSphere (TopPair.Hom.fst roundCirclePairIso.inv p) = p := by
  have h := congrArg (fun f : roundCirclePair ⟶ roundCirclePair ↦ TopPair.Hom.fst f p)
    roundCirclePairIso.inv_hom_id
  rw [TopPair.Hom.fst_comp, roundCirclePairIso_hom_fst] at h
  exact h

/-- Projection to a round equator followed by its hemisphere pole map is
exactly the native pole-and-factor map, with the original orientation. -/
private theorem nativeTorusPolePairMap_eq_projected_hemisphere (i : Fin 3) (b : Bool) :
    nativeTorusToGlobalPair ≫ equatorFactorPair i ≫ roundCirclePairIso.inv ≫
      hemisphereDiagonalMap b = nativeTorusPolePairMap i b := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp,
    nativeTorusPolePairMap_fst]
  change (OnePoint.homeomorphSphere (hemispherePole b),
      OnePoint.homeomorphSphere
        (TopPair.Hom.fst roundCirclePairIso.inv (equatorFactor i p))) =
    (nativePole b, trineSphereProjection i p)
  rw [roundCirclePairIso_inv_readout]
  apply Prod.ext
  · cases b <;> rfl
  · fin_cases i <;> rfl

/-- Both native pole coordinates agree with their ordinary hemisphere
coordinates after the literal relative projection. -/
private theorem nativeTorusPoleDegree_eq_projected_hemisphere (i : Fin 3) (b : Bool)
    (B : NativeTorusH₂) :
    nativeTorusPoleDegree i b B =
      hemisphereDegree b
        (TopPair.singularHomologyMap roundCirclePairIso.inv Zₘ 2
          (TopPair.singularHomologyMap (equatorFactorPair i) Zₘ 2
            (TopPair.singularHomologyMap nativeTorusToGlobalPair Zₘ 2 B))) := by
  change (TopPair.singularHomologyMap (nativeTorusPolePairMap i b) Zₘ 2 ≫
    diagonalRelativeDegree) B = _
  rw [← nativeTorusPolePairMap_eq_projected_hemisphere]
  simp only [TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply, hemisphereDegree]

private theorem roundArea_eq_equatorRelativeArea
    (a : ↥(roundCirclePair.singularHomology Zₘ 2)) :
    roundArea a = equatorRelativeArea
      (TopPair.singularHomologyMap roundCirclePairIso.inv Zₘ 2 a) := by
  change roundArea a = roundArea
    (TopPair.singularHomologyMap roundCirclePairIso.hom Zₘ 2
      (TopPair.singularHomologyMap roundCirclePairIso.inv Zₘ 2 a))
  apply congrArg roundArea
  rw [← ModuleCat.comp_apply, ← TopPair.singularHomologyMap_comp,
    Iso.inv_hom_id, TopPair.singularHomologyMap_id, ModuleCat.id_apply]

/-- The genuine relative integration pairing is twice pi times the sum
of the actual north and south pole degrees in every sphere factor. -/
theorem nativeEquatorRelativeArea_eq_nativeTorusDegrees (B : NativeTorusH₂) :
    nativeEquatorRelativeArea
        (TopPair.singularHomologyMap nativeTorusToGlobalPair Zₘ 2 B) =
      (2 * Real.pi) * ((∑ i : Fin 3, nativeTorusDegrees B i : ℤ) : ℝ) := by
  rw [nativeEquatorRelativeArea_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [roundArea_eq_equatorRelativeArea, equatorRelativeArea_eq_hemisphereDegrees,
    ← nativeTorusPoleDegree_eq_projected_hemisphere,
    ← nativeTorusPoleDegree_eq_projected_hemisphere, nativeTorusDegrees_apply, Int.cast_add]

end JainFirst.Pairwise.NativeTorusWeights

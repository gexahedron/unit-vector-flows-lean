module

public import JainFirst.PaperFaithful.Pearl.ProjectedCappedRelativeClass
import all JainFirst.PaperFaithful.Pearl.ProjectedCappedRelativeClass
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all TauCeti.AlgebraicTopology.Singular.Relative
import all TauCeti.Topology.Category.TopPair

/-! Naturality acts on the actual projected representative before
applying any map into a labelled polygon class group. -/

public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Set TauCeti

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {M N ι κ : Type} [TopologicalSpace M] [TopologicalSpace N]
  (A : ι → Set M) (B : κ → Set N) (i : ι) (j : κ)

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ

/-- A map of pairs carrying the specified ambient chain to the target's
specified chain carries the exact ordinary relative class as well. -/
theorem projectedCappedRelativeClass_naturality
    (F : C(M,N)) (hF : MapsTo F (A i) (B j))
    (c : (Cₛ M).X 2) (l : (Cₛ (A i)).X 1)
    (c' : (Cₛ N).X 2) (l' : (Cₛ (B j)).X 1)
    (hZero : PolygonClass.boundary (X := TopCat.of M) A
      (PolygonClass.ofChains (X := TopCat.of M) A c
        (PolygonClass.side (X := TopCat.of M) A i 1 l)) = 0)
    (hZero' : PolygonClass.boundary (X := TopCat.of N) B
      (PolygonClass.ofChains (X := TopCat.of N) B c'
        (PolygonClass.side (X := TopCat.of N) B j 1 l')) = 0)
    (hChain : (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom F)) Zₘ).f 2 c = c') :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N) (TopCat.ofHom F) hF) Zₘ 2
        (projectedCappedRelativeClass A i c l hZero) =
      projectedCappedRelativeClass B j c' l' hZero' := by
  change homologyMap (TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N) (TopCat.ofHom F) hF) Zₘ) 2
      (((TopPair.ofSubset (X := TopCat.of M) (A i)).singularChainComplex Zₘ).homologyπ 2
        (projectedCappedCycle A i c l hZero)) =
    (((TopPair.ofSubset (X := TopCat.of N) (B j)).singularChainComplex Zₘ).homologyπ 2
      (projectedCappedCycle B j c' l' hZero'))
  rw [moduleCat_homologyMap_homologyπ]
  congr 1
  apply moduleCat_iCycles_injective
  rw [moduleCat_iCycles_cyclesMap_apply, projectedCappedCycle_iCycles,
    projectedCappedCycle_iCycles, ← hChain]
  have hNat := TopPair.singularChainComplexπ_pair_naturality
    (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of N) (TopCat.ofHom F) hF) Zₘ
  rw [TopPair.ofSubsetMap_fst] at hNat
  have hPoint := congrArg
    (fun g : (Cₛ M) ⟶ (TopPair.ofSubset (X := TopCat.of N) (B j)).singularChainComplex Zₘ ↦ g.f 2 c) hNat
  exact hPoint.symm

end JainFirst.PaperFaithful.Pearl

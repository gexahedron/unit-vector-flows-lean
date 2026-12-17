module

public import JainFirst.MayerVietorisRelative
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-! # First homology of an open cover with an acyclic member

A connected overlap and vanishing first homology of the second member
make the first member surject onto the first homology of the union.
The proof uses excision and the relative exact sequence, without
fundamental groups or basepoints.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Topology

namespace JainFirst.Pairwise.OpenCoverHomology

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The first member of a two-set open cover generates first integral homology
when the other member has zero first homology and their overlap is path connected. -/
theorem inclusion_homologyOne_surjective {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [PathConnectedSpace ↥(V ∩ U)]
    (hV₁ : IsZero ((TopCat.toSSet.obj (TopCat.of V)).homology Zₘ 1)) :
    Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1
      (ContinuousMap.subtypeVal U)) := by
  let P := TopCat.openCoverLeftPair V U
  let : PathConnectedSpace P.snd := by
    change PathConnectedSpace ↥(V ∩ U)
    infer_instance
  have he : Epi (SSet.homologyMap (TopCat.toSSet.map P.map) Zₘ 1) := hV₁.epi _
  have hc : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) Zₘ 0 ≫
      (TopCat.toSSet.obj P.fst).homology₀ε Zₘ) := by
    rw [SSet.homologyMap_homology₀ε]
    infer_instance
  have hm : Mono (SSet.homologyMap (TopCat.toSSet.map P.map) Zₘ 0) :=
    mono_of_mono_fac (SSet.homologyMap_homology₀ε Zₘ (TopCat.toSSet.map P.map))
  have hP : IsZero (P.singularHomology Zₘ 1) :=
    P.isZero_singularHomology_of_epi_of_mono Zₘ rfl he hm
  have hVU : V ∪ U = Set.univ := by rw [Set.union_comm]; exact hUV
  have hrel : IsZero ((TopPair.ofSubset U).singularHomology Zₘ 1) :=
    hP.of_iso (TopCat.openCoverLeftHomologyIso Zₘ hV hU hVU 1).symm
  have hep := (TopPair.ofSubset U).epi_homologyMap_map_of_isZero Zₘ hrel
  exact (ModuleCat.epi_iff_surjective _).1 hep

end JainFirst.Pairwise.OpenCoverHomology

module

public import JainFirst.TrineDiscs
public import TauCeti.AlgebraicTopology.Singular.DiskSphere

/-!
# The relative singular homology class of the explicit trine disc

The disc gives a map of pairs from the standard two-disc with its boundary to
three spheres with their trine level. Its integral relative class is the image
of the standard oriented disc generator. The boundary calculation is expressed
using naturality of the connecting morphism of the pair.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Metric TauCeti

namespace JainFirst

/-- The three round spheres relative to their trine. -/
abbrev trinePair : TopPair.{0} :=
  TopPair.of (TopCat.ofHom (ContinuousMap.subtypeVal {p : TrineProduct |
    trineMomentCoordinates p = 0})) Topology.IsEmbedding.subtypeVal

/-- The explicit disc is continuous in round-sphere coordinates. -/
theorem continuous_roundTrineDisc : Continuous roundTrineDisc := by
  have h : Continuous trineDisc := mdifferentiable_trineDisc.continuous
  exact (OnePoint.homeomorphSphere.continuous.comp h.fst).prodMk
    ((OnePoint.homeomorphSphere.continuous.comp h.snd.fst).prodMk
      (OnePoint.homeomorphSphere.continuous.comp h.snd.snd))

/-- The map of pairs defined by the explicit disc, using the ordered real basis `1, I` of `ℂ`. -/
def trineDiscPairMap : diskBoundaryPair.{0} 2 ⟶ trinePair := by
  let c : TopCat.disk.{0} 2 → ℂ := fun z => Complex.orthonormalBasisOneI.repr.symm z.down.val
  have hc : Continuous c := Complex.orthonormalBasisOneI.repr.symm.continuous.comp
    (continuous_subtype_val.comp continuous_uliftDown)
  let f : C(TopCat.disk.{0} 2, TrineProduct) := ⟨fun z => roundTrineDisc (c z),
    continuous_roundTrineDisc.comp hc⟩
  let g' := f.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (w) : trineMomentCoordinates (g' w) = 0 := by
    apply trineDisc_boundary
    change ‖Complex.orthonormalBasisOneI.repr.symm
      (TopCat.diskBoundaryInclusion 2 w).down.val‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    exact TopCat.norm_diskBoundaryInclusion w
  let g : C(TopCat.diskBoundary.{0} 2, TrineLevel) :=
    ⟨fun w => ⟨g' w, hg w⟩, g'.continuous.subtype_mk hg⟩
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom g) (by ext; rfl)

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The integral relative two-class represented by the explicit trine disc. -/
def trineDiscClass : intCoeffs ⟶ trinePair.singularHomology intCoeffs 2 :=
  (singularHomologyDiskBoundaryPairIso intCoeffs 2).inv ≫
    TopPair.singularHomologyMap trineDiscPairMap intCoeffs 2

/-- The cyclic factor permutation on the product and its trine subspace. -/
def trinePairRotate : trinePair ⟶ trinePair := by
  let g : C(TrineProduct, TrineProduct) :=
    ⟨fun p => (p.2.2, p.1, p.2.1), continuous_snd.snd.prodMk
      (continuous_fst.prodMk continuous_snd.fst)⟩
  have hg (p : TrineLevel) : trineMomentCoordinates (g p.val) = 0 := by
    have hp := (trineMoment_eq_zero_iff _).mp
      ((trineMomentCoordinates_eq_zero_iff _).mp p.property)
    apply (trineMomentCoordinates_eq_zero_iff _).mpr
    apply (trineMoment_eq_zero_iff _).mpr
    change (p.val.2.2 : Vec3) + ((p.val.1 : Vec3) + (p.val.2.1 : Vec3)) = 0
    rw [add_comm, add_assoc, hp]
  let h : C(TrineLevel, TrineLevel) :=
    ⟨fun p => ⟨g p.val, hg p⟩, (g.continuous.comp continuous_subtype_val).subtype_mk hg⟩
  exact TopPair.ofHom (TopCat.ofHom g) (TopCat.ofHom h) (by ext; rfl)

/-- The three integral relative classes obtained by putting the constant factor in
positions zero, one and two. -/
def trineDiscClasses (i : Fin 3) : intCoeffs ⟶ trinePair.singularHomology intCoeffs 2 :=
  trineDiscClass ≫ TopPair.singularHomologyMap ((End.of trinePairRotate) ^ i.val).asHom intCoeffs 2

/-- The boundary of the relative class is the pushforward of the circle generator. -/
theorem trineDiscClass_boundary :
    trineDiscClass ≫ trinePair.singularHomologyδ intCoeffs 2 1 =
      (reducedSingularHomologyTopCatSphereIso intCoeffs 1).inv ≫
        (reducedSingularHomologyι intCoeffs 1).app (TopCat.diskBoundary.{0} 2) ≫
          SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd trineDiscPairMap)) intCoeffs 1 := by
  rw [trineDiscClass, Category.assoc,
    ← TopPair.singularHomologyδ_naturality intCoeffs trineDiscPairMap 2 1 (by decide)]
  erw [singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ_assoc intCoeffs 1]
  exact Category.assoc _ _ _

end JainFirst

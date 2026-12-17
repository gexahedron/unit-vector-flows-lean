module

public import JainFirst.TrineTopologicalCore
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic

@[expose] public noncomputable section
open AlgebraicTopology CategoryTheory TauCeti
namespace JainFirst

/-- The three round spheres relative to their trine. -/
abbrev trinePair : TopPair.{0} :=
  TopPair.of (TopCat.ofHom (ContinuousMap.subtypeVal {p : TrineProduct |
    trineMomentCoordinates p = 0})) Topology.IsEmbedding.subtypeVal


local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The second integral relative homology of the product of the three spheres and its trine. -/
abbrev IntegralTrineRelativeSecondHomology := trinePair.singularHomology intCoeffs 2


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

end JainFirst

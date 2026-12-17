module

public import JainFirst.Floer.Cards.ClassInvariant2Map
import all JainFirst.Floer.Cards.ClassInvariant2Map
import all JainFirst.RelativeEvaluation
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair
import all TauCeti.AlgebraicTopology.Singular.Relative
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Naturality of the ordinary-disc inclusion in integral labelled classes

The map on the actual labelled cone agrees with the ordinary relative map on
each disc summand. The label map can identify or permute labels. The proof lifts
an arbitrary relative homology class to chains, so no representability by an
individual geometric disc and no quotient by area or Maslov is assumed.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex TauCeti

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

/-- Labelled pushforward commutes with the actual ordinary relative disc inclusion.
In particular this applies to the block's inverse Bool/Fin-two relabelling. -/
theorem polygonClass_map_disc {ι κ : Type} {X Y : TopCat.{0}}
    (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y) (label : ι → κ)
    (hf : ∀ i, Set.MapsTo f (L i) (A (label i))) (i : ι)
    (z : ↥((TopPair.ofSubset (L i)).singularHomology Zₘ 2)) :
    PolygonClass.map L A f label hf (PolygonClass.disc L i z) =
      PolygonClass.disc A (label i)
        (TopPair.singularHomologyMap (TopPair.ofSubsetMap f (hf i)) Zₘ 2 z) := by
  let P := TopPair.ofSubset (L i)
  let Q := TopPair.ofSubset (A (label i))
  let R := P.singularChainComplex Zₘ
  let S := Q.singularChainComplex Zₘ
  let F := TopPair.singularChainComplexMap (TopPair.ofSubsetMap f (hf i)) Zₘ
  obtain ⟨x, hx⟩ := R.moduleCat_homologyπ_surjective 2 z
  have hex := (shortExact_iff_degreewise_shortExact _).mp
    (P.shortExact_singularChainComplexShortComplex Zₘ)
  have hsur : Function.Surjective
      ((P.singularChainComplexπ Zₘ).f 2 : (Cₛ X).X 2 → R.X 2) :=
    (hex 2).moduleCat_surjective_g
  obtain ⟨c, hc⟩ := hsur (R.iCycles 2 x)
  change (Cₛ X).X 2 at c
  have hdc : (P.singularChainComplexπ Zₘ).f 1 ((Cₛ X).d 2 1 c) = 0 := by
    change (P.singularChainComplexπ Zₘ).f 1
      (((TopPair.toSSetPair.obj P).right.chainComplex Zₘ).d 2 1 c) = 0
    rw [← ModuleCat.comp_apply, ← (P.singularChainComplexπ Zₘ).comm,
      ModuleCat.comp_apply, hc]
    exact R.iCycles_d_apply 2 1 x
  have hex1 : ∀ v : (Cₛ X).X 1, (P.singularChainComplexπ Zₘ).f 1 v = 0 →
      ∃ l : (Cₛ (TopCat.of (L i))).X 1,
        (P.singularChainComplexShortComplex Zₘ).f.f 1 l = v :=
    (ShortComplex.moduleCat_exact_iff _).mp (hex 1).exact
  obtain ⟨l, hl⟩ := hex1 _ hdc
  obtain ⟨x', hx', hdisc⟩ := PolygonClass.disc_ofChains L i c l hl.symm
  have hxx : x' = x := by
    apply (ModuleCat.mono_iff_injective (R.iCycles 2)).mp inferInstance
    exact hx'.trans hc
  rw [hxx, hx] at hdisc
  let g := PolygonClass.labelRestriction L A f label hf i
  have hinc : 𝔐 g ≫ (Q.singularChainComplexShortComplex Zₘ).f =
      (P.singularChainComplexShortComplex Zₘ).f ≫ 𝔐 f := by
    change 𝔐 g ≫ 𝔐 (TopCat.ofHom (ContinuousMap.subtypeVal (A (label i)))) =
      𝔐 (TopCat.ofHom (ContinuousMap.subtypeVal (L i))) ≫ 𝔐 f
    simp only [SSet.chainComplexMap, ← Functor.map_comp]
    rfl
  have hbound : (Cₛ Y).d 2 1 ((𝔐 f).f 2 c) =
      (Q.singularChainComplexShortComplex Zₘ).f.f 1 ((𝔐 g).f 1 l) := by
    rw [← ModuleCat.comp_apply, (𝔐 f).comm, ModuleCat.comp_apply, ← hl]
    exact (ConcreteCategory.congr_hom (congrArg (fun h ↦ h.f 1) hinc) l).symm
  obtain ⟨y, hy, hyDisc⟩ := PolygonClass.disc_ofChains A (label i)
    ((𝔐 f).f 2 c) ((𝔐 g).f 1 l) hbound
  have hcycle : y = cyclesMap F 2 x := by
    apply (ModuleCat.mono_iff_injective (S.iCycles 2)).mp inferInstance
    rw [hy, moduleCat_iCycles_cyclesMap_apply, ← hc]
    have hnat := congrArg (fun h ↦ h.f 2)
      (TopPair.singularChainComplexπ_pair_naturality
        (TopPair.ofSubsetMap f (hf i)) Zₘ)
    simp only [comp_f, TopPair.ofSubsetMap_fst] at hnat
    exact ConcreteCategory.congr_hom hnat c
  have hyClass : S.homologyπ 2 y =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap f (hf i)) Zₘ 2 z := by
    rw [hcycle, ← moduleCat_homologyMap_homologyπ, hx]
  rw [hdisc, PolygonClass.map_ofChains, PolygonClass.labelledMap_side]
  exact hyDisc.symm.trans (congrArg (PolygonClass.disc A (label i)) hyClass)

end JainFirst.Native.Slice.Block

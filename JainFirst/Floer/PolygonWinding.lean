module

public import JainFirst.Floer.NormalizedPolygonClass
public import JainFirst.Floer.PolygonClassOrientation
import all JainFirst.RelativeEvaluationCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquareCore
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Relative winding on a polygon with labelled sides

The homotopy from the zero section to each labelled boundary section gives
a primitive of the pulled-back Thom cocycle on that label. These primitives
define a linear evaluation on the signed polygon class. On a filled polygon
the boundary prisms cancel along the labelled sides. The input and output
prisms occur with opposite signs in the normalized class.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber

open scoped Simplicial BigOperators ContDiff Manifold

namespace JainFirst.Floer

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

local instance polygonWindingLinear : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ
local notation "Cmap" f => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

variable {X : TopCat.{0}} {P : TopPair.{0}} {O : Type} (L : O → Set X)
  (z : X ⟶ P.fst) (s : ∀ j, TopCat.of (L j) ⟶ P.snd)
  (H : ∀ j, TopCat.Homotopy (TopCat.ofHom (ContinuousMap.subtypeVal (L j)) ≫ z) (s j ≫ P.map))
  (η : ((Cᵣ P).linearYonedaObj ℤ Zₘ).cycles 2)

/-- The ambient representative of a relative winding cocycle. -/
abbrev windingCocycle : (Cₛ P.fst).X 2 ⟶ Zₘ :=
  (P.singularChainComplexπ Zₘ).f 2 ≫ ((Cᵣ P).linearYonedaObj ℤ Zₘ).iCycles 2 η

/-- A relative cycle represented by an ambient chain has the same winding in
the cochain and homology descriptions, including after a map of pairs. -/
theorem windingCocycle_apply_of_cycle {Q : TopPair.{0}} (f : Q ⟶ P)
    (chain : (Cₛ Q.fst).X 2) (cycle : (Cᵣ Q).cycles 2)
    (hcycle : (Cᵣ Q).iCycles 2 cycle = (Q.singularChainComplexπ Zₘ).f 2 chain) :
    ((Cmap (TopPair.Hom.fst f)).f 2 ≫ windingCocycle η) chain =
      P.singularKronecker ℤ 2 (((Cᵣ P).linearYonedaObj ℤ Zₘ).homologyπ 2 η)
        (TopPair.singularHomologyMap f Zₘ 2 ((Cᵣ Q).homologyπ 2 cycle)) := by
  let e : (Cᵣ P).X 2 ⟶ Zₘ := ((Cᵣ P).linearYonedaObj ℤ Zₘ).iCycles 2 η
  let g := TopPair.singularChainComplexMap f Zₘ
  have hw : (Cmap (TopPair.Hom.fst f)).f 2 ≫ windingCocycle η =
      (Q.singularChainComplexπ Zₘ).f 2 ≫ g.f 2 ≫ e := by
    change (Cmap (TopPair.Hom.fst f)).f 2 ≫ (P.singularChainComplexπ Zₘ).f 2 ≫ e = _
    rw [← Category.assoc, ← comp_f, TopPair.singularChainComplexπ_pair_naturality,
      comp_f, Category.assoc]
  have hk : (Cᵣ Q).homologyπ 2 ≫ TopPair.singularHomologyMap f Zₘ 2 ≫
      P.singularKronecker ℤ 2 (((Cᵣ P).linearYonedaObj ℤ Zₘ).homologyπ 2 η) =
      (Cᵣ Q).iCycles 2 ≫ g.f 2 ≫ e := by
    change (Cᵣ Q).homologyπ 2 ≫ homologyMap g 2 ≫ _ = _
    rw [homologyπ_naturality_assoc, TopPair.singularKronecker_def,
      ChainComplex.kronecker_homologyπ, cyclesMap_i_assoc]
  rw [hw]
  change (g.f 2 ≫ e) ((Q.singularChainComplexπ Zₘ).f 2 chain) = _
  exact (congrArg (g.f 2 ≫ e) hcycle.symm).trans (ConcreteCategory.congr_hom hk cycle).symm

private theorem cocycle_closed :
    (Cₛ P.fst).d 3 2 ≫ windingCocycle η = 0 := by
  rw [← Hom.comm_assoc, ChainComplex.d_comp_linearYonedaObj_iCycles, comp_zero]

private theorem cocycle_on_boundary :
    (Cmap P.map).f 2 ≫ windingCocycle η = 0 := by
  change (P.singularChainComplexShortComplex Zₘ).f.f 2 ≫
    (P.singularChainComplexShortComplex Zₘ).g.f 2 ≫ _ = 0
  rw [← Category.assoc, ← comp_f, ShortComplex.zero, zero_f, zero_comp]

/-- Evaluating the winding cocycle on a homotopy prism over a path. -/
abbrev windingPrismCochain {T : TopCat.{0}} {u v : T ⟶ P.fst} (h : TopCat.Homotopy u v) :
    (Cₛ T).X 1 ⟶ Zₘ :=
  (h.toSSet.chainComplexMap Zₘ).hom 1 2 ≫ windingCocycle η

private theorem cocycle_prism {T : TopCat.{0}} {u v : T ⟶ P.fst}
    (h : TopCat.Homotopy u v) :
    (Cmap u).f 2 ≫ windingCocycle η =
      (Cmap v).f 2 ≫ windingCocycle η + (Cₛ T).d 2 1 ≫ windingPrismCochain η h := by
  let k : Homotopy (Cmap u) (Cmap v) := h.toSSet.chainComplexMap Zₘ
  have hk : (Cmap u).f 2 =
      (Cₛ T).d 2 1 ≫ k.hom 1 2 + k.hom 2 3 ≫ (Cₛ P.fst).d 3 2 +
        (Cmap v).f 2 := by
    simpa only [dNext_eq k.hom (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
      prevD_eq k.hom (show (ComplexShape.down ℕ).Rel 3 2 from rfl)] using k.comm 2
  rw [hk, Preadditive.add_comp, Preadditive.add_comp,
    Category.assoc (k.hom 2 3), cocycle_closed, comp_zero, add_zero, Category.assoc, add_comm]

private abbrev ambientWinding : (Cₛ X).X 2 ⟶ Zₘ :=
  (Cmap z).f 2 ≫ windingCocycle η

private def sideWinding : (labelledChains X L).X 1 ⟶ Zₘ :=
  PolygonClass.labelCochain L 1 (fun j ↦ windingPrismCochain η (H j))

private theorem sideWinding_comm :
    (labelledChains X L).d 2 1 ≫ sideWinding L z s H η =
      (labelledInclusion X L).f 2 ≫ ambientWinding z η := by
  apply PolygonClass.side_ext L 2
  intro j
  rw [PolygonClass.side_labelledInclusion_assoc]
  change ((Sigma.ι (fun j => Cₛ (TopCat.of (L j))) j).f 2) ≫ _ = _
  rw [Hom.comm_assoc]
  change (Cₛ (TopCat.of (L j))).d 2 1 ≫ PolygonClass.side L j 1 ≫ sideWinding L z s H η = _
  rw [sideWinding, PolygonClass.side_labelCochain]
  change _ = (Cmap (TopCat.ofHom (ContinuousMap.subtypeVal (L j)))).f 2 ≫ (Cmap z).f 2 ≫ _
  rw [← Category.assoc ((Cmap (TopCat.ofHom (ContinuousMap.subtypeVal (L j)))).f 2),
    SSet.chainComplexMap_f_comp, ← Functor.map_comp, cocycle_prism η (H j)]
  rw [Functor.map_comp, ← SSet.chainComplexMap_f_comp, Category.assoc, cocycle_on_boundary,
    comp_zero, zero_add]

/-- Pull a relative winding cocycle back to the signed labelled chain complex.
The homotopy on each boundary label supplies the correction to the ambient cocycle. -/
def polygonWindingOnClasses : PolygonClass X L →ₗ[ℤ] ℤ := by
  let f := labelledInclusion X L
  let w : (polygonComplex X L).X 2 ⟶ Zₘ :=
    sndX f 2 ≫ ambientWinding z η + fstX f 2 1 rfl ≫ sideWinding L z s H η
  refine ((polygonComplex X L).descOpcycles w 3 (by simp) ?_).hom
  have hb : (Cₛ X).d 3 2 ≫ ambientWinding z η = 0 := by
    rw [← Hom.comm_assoc, cocycle_closed, comp_zero]
  have hab := sideWinding_comm L z s H η
  change d f 3 2 ≫ (sndX f 2 ≫ ambientWinding z η + fstX f 2 1 rfl ≫ sideWinding L z s H η) = 0
  rw [Preadditive.comp_add, d_sndX_assoc f 3 2 rfl, d_fstX_assoc f 3 2 1 rfl rfl,
    Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, Category.assoc,
    Category.assoc, hb, hab, comp_zero, add_zero, add_neg_cancel]

private theorem polygonWindingOnClasses_ofChains (c : (Cₛ X).X 2) (l : (labelledChains X L).X 1) :
    polygonWindingOnClasses L z s H η (PolygonClass.ofChains L c l) =
      (ambientWinding z η c : ℤ) - sideWinding L z s H η l := by
  unfold polygonWindingOnClasses PolygonClass.ofChains
  let f := labelledInclusion X L
  change ((polygonComplex X L).pOpcycles 2 ≫ (polygonComplex X L).descOpcycles _ 3 _ _)
    (inrX f 2 c - inlX f 1 2 rfl l) = _
  rw [p_descOpcycles]
  let k : (polygonComplex X L).X 2 ⟶ Zₘ :=
    sndX f 2 ≫ ambientWinding z η + fstX f 2 1 rfl ≫ sideWinding L z s H η
  change k (inrX f 2 c - inlX f 1 2 rfl l) = _
  have hr : inrX f 2 ≫ k = ambientWinding z η := by
    dsimp only [k]
    rw [Preadditive.comp_add, inrX_sndX_assoc, inrX_fstX_assoc f 2 1 rfl, zero_comp, add_zero]
  have hl : inlX f 1 2 rfl ≫ k = sideWinding L z s H η := by
    dsimp only [k]
    rw [Preadditive.comp_add, inlX_sndX_assoc, inlX_fstX_assoc, zero_comp, zero_add]
  rw [map_sub]
  change ((inrX f 2 ≫ k) c : ℤ) - (inlX f 1 2 rfl ≫ k) l = _
  rw [hr, hl]


private theorem windingPrism_naturality {T U : TopCat.{0}} {u v : T ⟶ P.fst} {u' v' : U ⟶ P.fst}
    (f : U ⟶ T) (h : TopCat.Homotopy u v) (h' : TopCat.Homotopy u' v')
    (hh : (f ▷ TopCat.I) ≫ h.h = h'.h) :
    (Cmap f).f 1 ≫ windingPrismCochain η h = windingPrismCochain η h' := by
  have hw : (TopCat.toSSet.map f ▷ Δ[1]) ≫ h.toSSet.h =
      h'.toSSet.h ≫ TopCat.toSSet.map (𝟙 P.fst) := by
    rw [TopCat.toSSet.map_id, Category.comp_id]
    simp only [TopCat.Homotopy.toSSet]
    rw [← whisker_exchange_assoc (TopCat.toSSet.map f) SSet.stdSimplex.toSSetObjI,
      Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.map_comp, hh]
  have hc := h'.toSSet.chainComplexMap_hom_comm h.toSSet hw Zₘ 1 2
  have hid : (Cmap (𝟙 P.fst)).f 2 = 𝟙 ((Cₛ P.fst).X 2) := by
    rw [TopCat.toSSet.map_id]
    let Y := TopCat.toSSet.obj P.fst
    change (SSet.chainComplexMap (𝟙 Y) Zₘ).f 2 = 𝟙 ((Y.chainComplex Zₘ).X 2)
    apply (Y.isColimitChainComplexXCofan Zₘ 2).hom_ext
    rintro ⟨x⟩
    change Y.ιChainComplex x ≫ (SSet.chainComplexMap (𝟙 Y) Zₘ).f 2 =
      Y.ιChainComplex x ≫ 𝟙 ((Y.chainComplex Zₘ).X 2)
    rw [SSet.ι_chainComplexMap_f, Category.comp_id]
    rfl
  change (Cmap f).f 1 ≫ (h.toSSet.chainComplexMap Zₘ).hom 1 2 =
    (h'.toSSet.chainComplexMap Zₘ).hom 1 2 ≫ (Cmap (𝟙 P.fst)).f 2 at hc
  rw [hid, Category.comp_id] at hc
  change _ ≫ (h.toSSet.chainComplexMap Zₘ).hom 1 2 ≫ _ =
    (h'.toSSet.chainComplexMap Zₘ).hom 1 2 ≫ _
  rw [← Category.assoc, hc]

/-- A common winding cocycle with the prescribed radial homotopies restricts to
the relative winding pairing on each literal boundary label. -/
theorem polygonWindingOnClasses_disc (j : O)
    (f : TopPair.ofSubset (X := X) (L j) ⟶ P)
    (h : TopCat.Homotopy z (TopPair.Hom.fst f))
    (hh : (TopCat.ofHom (ContinuousMap.subtypeVal (L j)) ▷ TopCat.I) ≫ h.h = (H j).h)
    (B : ↥((TopPair.ofSubset (X := X) (L j)).singularHomology Zₘ 2)) :
    polygonWindingOnClasses L z s H η (PolygonClass.disc L j B) =
      P.singularKronecker ℤ 2 (((Cᵣ P).linearYonedaObj ℤ Zₘ).homologyπ 2 η)
        (TopPair.singularHomologyMap f Zₘ 2 B) := by
  let Q := TopPair.ofSubset (X := X) (L j)
  let R := Cᵣ Q
  obtain ⟨x, hx⟩ := R.moduleCat_homologyπ_surjective 2 B
  have hex := (shortExact_iff_degreewise_shortExact _).mp
    (Q.shortExact_singularChainComplexShortComplex Zₘ)
  have hsur : Function.Surjective ((Q.singularChainComplexπ Zₘ).f 2 : (Cₛ X).X 2 → R.X 2) :=
    (hex 2).moduleCat_surjective_g
  obtain ⟨c, hc⟩ := hsur (R.iCycles 2 x)
  change (Cₛ X).X 2 at c
  have hdc : (Q.singularChainComplexπ Zₘ).f 1 ((Cₛ X).d 2 1 c) = 0 := by
    change (Q.singularChainComplexπ Zₘ).f 1
      (((TopPair.toSSetPair.obj Q).right.chainComplex Zₘ).d 2 1 c) = 0
    rw [← ModuleCat.comp_apply, ← (Q.singularChainComplexπ Zₘ).comm,
      ModuleCat.comp_apply, hc]
    exact R.iCycles_d_apply 2 1 x
  have hex1 : ∀ v : (Cₛ X).X 1, (Q.singularChainComplexπ Zₘ).f 1 v = 0 →
      ∃ l : (Cₛ (TopCat.of (L j))).X 1,
        (Q.singularChainComplexShortComplex Zₘ).f.f 1 l = v :=
    (ShortComplex.moduleCat_exact_iff _).mp (hex 1).exact
  obtain ⟨l, hl⟩ := hex1 _ hdc
  obtain ⟨x', hx', hdisc⟩ := PolygonClass.disc_ofChains L j c l hl.symm
  have hxx : x' = x := by
    apply (ModuleCat.mono_iff_injective (R.iCycles 2)).mp inferInstance
    exact hx'.trans hc
  rw [hxx, hx] at hdisc
  rw [hdisc, polygonWindingOnClasses_ofChains]
  have hw := ConcreteCategory.congr_hom (cocycle_prism η h) c
  change ambientWinding z η c =
    ((Cmap (show X ⟶ P.fst from TopPair.Hom.fst f)).f 2 ≫ windingCocycle η) c +
      windingPrismCochain η h ((Cₛ X).d 2 1 c) at hw
  have hp := windingPrism_naturality η (TopCat.ofHom (ContinuousMap.subtypeVal (L j))) h (H j) hh
  have hside : sideWinding L z s H η (PolygonClass.side L j 1 l) =
      windingPrismCochain η h ((Cₛ X).d 2 1 c) := by
    change (PolygonClass.side L j 1 ≫ sideWinding L z s H η) l = _
    rw [sideWinding, PolygonClass.side_labelCochain, ← hp, ModuleCat.comp_apply, ← hl]
    rfl
  change (ambientWinding z η c : ℤ) - sideWinding L z s H η (PolygonClass.side L j 1 l) = _
  rw [hw, hside, add_sub_cancel_right]
  exact (windingCocycle_apply_of_cycle η f c x hc.symm).trans
    (congrArg (fun B ↦ P.singularKronecker ℤ 2 (((Cᵣ P).linearYonedaObj ℤ Zₘ).homologyπ 2 η)
      (TopPair.singularHomologyMap f Zₘ 2 B)) hx)

section ExpandedDisk

variable {E M B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [MetricSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M} {D : PolygonData d form}

variable (Q : PolygonExpansion D) (label : Fin (n + 1) → O)
  (F : C(closedDisc, X)) (S : ∀ i, C(ChordInterval, L (label i)))
  {w : TopCat.of closedDisc ⟶ P.fst} (h : TopCat.Homotopy (TopCat.ofHom F ≫ z) w)

private abbrev sideDomainPath (i : Fin (n + 1)) : C(ChordInterval, closedDisc) :=
  boundaryInclusion.comp (Q.sideArc i)

private abbrev endDomainPath (i : Fin (n + 1)) : C(ChordInterval, closedDisc) :=
  boundaryInclusion.comp (boundaryArc (Q.beginAngle i) (Q.endAngle i))

private theorem windingPrism_compare {T U A : TopCat.{0}} {u v : T ⟶ P.fst} {u' v' : U ⟶ P.fst}
    (f : A ⟶ T) (g : A ⟶ U) (h : TopCat.Homotopy u v) (h' : TopCat.Homotopy u' v')
    (hh : (f ▷ TopCat.I) ≫ h.h = (g ▷ TopCat.I) ≫ h'.h) :
    (Cmap f).f 1 ≫ windingPrismCochain η h = (Cmap g).f 1 ≫ windingPrismCochain η h' := by
  let k : TopCat.Homotopy (g ≫ u') (g ≫ v') := h'.comp (ContinuousMap.Homotopy.refl g.hom)
  have hk : (g ▷ TopCat.I) ≫ h'.h = k.h := by
    ext x
    rfl
  rw [windingPrism_naturality η f h k (hh.trans hk), windingPrism_naturality η g h' k hk]

/-- Pulling the Thom cocycle back to an expanded polygon leaves only the
prisms over its chord intervals. The prisms on labelled sides cancel. -/
private theorem winding_conedClass
    (hs : ∀ i, (TopCat.ofHom (sideDomainPath Q i) ▷ TopCat.I) ≫ h.h =
      (TopCat.ofHom (S i) ▷ TopCat.I) ≫ (H (label i)).h) :
    polygonWindingOnClasses L z s H η (Q.conedClass L label F S) =
      ((Cmap w).f 2 ≫ windingCocycle η) Q.fundamentalChain +
        ∑ i, windingPrismCochain η h (simplexChain ((endDomainPath Q i).comp orientedEdge)) := by
  rw [PolygonExpansion.conedClass, polygonWindingOnClasses_ofChains]
  have hw : (Cmap (TopCat.ofHom F)).f 2 ≫ ambientWinding z η =
      (Cmap w).f 2 ≫ windingCocycle η + (Cₛ (TopCat.of closedDisc)).d 2 1 ≫ windingPrismCochain η h := by
    rw [← Category.assoc, SSet.chainComplexMap_f_comp, ← Functor.map_comp]
    exact cocycle_prism η h
  rw [← ModuleCat.comp_apply, hw]
  change ((Cmap w).f 2 ≫ windingCocycle η) Q.fundamentalChain +
      windingPrismCochain η h ((Cₛ (TopCat.of closedDisc)).d 2 1 Q.fundamentalChain) -
      sideWinding L z s H η _ = _
  rw [Q.d_fundamentalChain]
  simp only [map_sum, map_add, ← ContinuousMap.comp_assoc]
  have hside (i : Fin (n + 1)) :
      windingPrismCochain η h (simplexChain ((sideDomainPath Q i).comp orientedEdge)) =
        sideWinding L z s H η (PolygonClass.side L (label i) 1
          (simplexChain ((S i).comp orientedEdge))) := by
    let f := TopCat.ofHom (sideDomainPath Q i)
    let g := TopCat.ofHom (S i)
    let e := squareSimplexChain (X := TopCat.of ChordInterval) orientedEdge
    have hf : (Cmap f).f 1 e = simplexChain ((sideDomainPath Q i).comp orientedEdge) :=
      chainComplexMap_squareSimplexChain f orientedEdge
    have hg : (Cmap g).f 1 e = simplexChain ((S i).comp orientedEdge) :=
      chainComplexMap_squareSimplexChain g orientedEdge
    rw [← hf, ← hg]
    change ((Cmap f).f 1 ≫ windingPrismCochain η h) e =
      ((Cmap g).f 1 ≫ PolygonClass.side L (label i) 1 ≫ sideWinding L z s H η) e
    rw [windingPrism_compare η f g h (H (label i)) (hs i), sideWinding, PolygonClass.side_labelCochain]

  simp only [hside, Finset.sum_add_distrib]
  abel

/-- The cocycle on the expanded fundamental chain pairs with the positive disc
class under a map of pairs out of the standard disc. -/
theorem PolygonExpansion.winding_fundamentalChain
    (f : diskBoundaryPair.{0} 2 ⟶ P) :
    ((Cmap (TopCat.ofHom complexToStandardDisc ≫ TopPair.Hom.fst f)).f 2 ≫
      windingCocycle η) Q.fundamentalChain =
      P.singularKronecker ℤ 2 (((Cᵣ P).linearYonedaObj ℤ Zₘ).homologyπ 2 η)
        (TopPair.singularHomologyMap f Zₘ 2 complexOrientedDiskClass) := by
  obtain ⟨cycle, hchain, hclass⟩ := Q.standardFundamentalChain_represents
  rw [Functor.map_comp, ← SSet.chainComplexMap_f_comp, Category.assoc, ModuleCat.comp_apply,
    ← Q.standardFundamentalChain_eq]
  erw [windingCocycle_apply_of_cycle η f Q.standardFundamentalChain cycle hchain, hclass]

end ExpandedDisk

section Output

variable {M : Type} [TopologicalSpace M] (A : O → Set M)
  (z₀ : TopCat.of M ⟶ P.fst)
  (s₀ : ∀ j, TopCat.of (A j) ⟶ P.snd)
  (H₀ : ∀ j, TopCat.Homotopy (TopCat.ofHom (ContinuousMap.subtypeVal (A j)) ≫ z₀) (s₀ j ≫ P.map))

private theorem winding_outputReversalClass
    (γ : C(ChordInterval, M)) (v : TopCat.of ChordInterval ⟶ P.snd)
    (k : TopCat.Homotopy (TopCat.ofHom γ ≫ z₀) (v ≫ P.map)) :
    polygonWindingOnClasses A z₀ s₀ H₀ η (outputReversalClass A γ) =
      windingPrismCochain η k (simplexChain ((reverseChord (ContinuousMap.id ChordInterval)).comp orientedEdge)) +
        windingPrismCochain η k (simplexChain orientedEdge) := by
  let idPath := ContinuousMap.id ChordInterval
  have hc : outputReversalChain γ = (Cmap (TopCat.ofHom γ)).f 2 (outputReversalChain idPath) := by
    unfold outputReversalChain idPath
    simp only [map_add, ContinuousMap.id_comp, ContinuousMap.id_apply]
    have hmap (g : C(Convexity.StdSimplex ℝ (Fin 3), ChordInterval)) :
        (Cmap (TopCat.ofHom γ)).f 2 (simplexChain g) = simplexChain (γ.comp g) :=
      chainComplexMap_squareSimplexChain (TopCat.ofHom γ) g
    rw [hmap, hmap, ContinuousMap.comp_const]
  have hp : (Cmap (TopCat.ofHom γ)).f 2 ≫ ambientWinding z₀ η =
      (Cₛ (TopCat.of ChordInterval)).d 2 1 ≫ windingPrismCochain η k := by
    rw [← Category.assoc, SSet.chainComplexMap_f_comp, ← Functor.map_comp, cocycle_prism η k,
      Functor.map_comp, ← SSet.chainComplexMap_f_comp, Category.assoc, cocycle_on_boundary,
      comp_zero, zero_add]
  rw [outputReversalClass, polygonWindingOnClasses_ofChains, map_zero, sub_zero, hc,
    ← ModuleCat.comp_apply, hp, ModuleCat.comp_apply, outputReversalChain_boundary, map_add]
  rfl

end Output

section SignedPolygon

variable {E M B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [MetricSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M} {D : PolygonData d form}
  {Q : PolygonExpansion D} (A : O → Set M) (label : Fin (n + 1) → O)
  {chord : Fin (n + 1) → C(ChordInterval, M)} (u : FilledPolygon Q (A ∘ label) chord)
  (z₀ : TopCat.of M ⟶ P.fst)
  (s₀ : ∀ j, TopCat.of (A j) ⟶ P.snd)
  (H₀ : ∀ j, TopCat.Homotopy (TopCat.ofHom (ContinuousMap.subtypeVal (A j)) ≫ z₀) (s₀ j ≫ P.map))

/-- The cocycle on the literal normalized polygon class is the capped cocycle
plus the forward input prisms and minus the forward output prism. -/
theorem FilledPolygon.winding_normalizedPolygonClass {w : TopCat.of closedDisc ⟶ P.fst}
    (h : TopCat.Homotopy (TopCat.ofHom u.map ≫ z₀) w)
    (hs : ∀ i, (TopCat.ofHom (boundaryInclusion.comp (Q.sideArc i)) ▷ TopCat.I) ≫ h.h =
      (TopCat.ofHom (u.sideMap i) ▷ TopCat.I) ≫ (H₀ (label i)).h)
    (v : Fin (n + 1) → (TopCat.of ChordInterval ⟶ P.snd))
    (k : ∀ i, TopCat.Homotopy (TopCat.ofHom (chord i) ≫ z₀) (v i ≫ P.map))
    (hk : ∀ i, (TopCat.ofHom (boundaryInclusion.comp
      (boundaryArc (Q.beginAngle i) (Q.endAngle i))) ▷ TopCat.I) ≫ h.h =
        (TopCat.ofHom (if i = 0 then reverseChord (ContinuousMap.id ChordInterval)
          else ContinuousMap.id ChordInterval) ▷ TopCat.I) ≫ (k i).h) :
    polygonWindingOnClasses A z₀ s₀ H₀ η (u.normalizedPolygonClassWithLabels A label) =
      ((Cmap w).f 2 ≫ windingCocycle η) Q.fundamentalChain +
        (∑ i : Fin n, windingPrismCochain η (k i.succ) (simplexChain orientedEdge)) -
        windingPrismCochain η (k 0) (simplexChain orientedEdge) := by
  rw [FilledPolygon.normalizedPolygonClassWithLabels, map_sub,
    u.polygonClassWithLabels_eq_conedClass A label,
    winding_conedClass A z₀ s₀ H₀ η Q label u.map u.sideMap h hs,
    winding_outputReversalClass η A z₀ s₀ H₀ (chord 0) (v 0) (k 0)]
  have he (i : Fin (n + 1)) :
      windingPrismCochain η h (simplexChain ((endDomainPath Q i).comp orientedEdge)) =
        windingPrismCochain η (k i) (simplexChain ((if i = 0 then reverseChord (ContinuousMap.id ChordInterval)
          else ContinuousMap.id ChordInterval).comp orientedEdge)) := by
    let f := TopCat.ofHom (endDomainPath Q i)
    let g := TopCat.ofHom (if i = 0 then reverseChord (ContinuousMap.id ChordInterval)
      else ContinuousMap.id ChordInterval)
    let edge := squareSimplexChain (X := TopCat.of ChordInterval) orientedEdge
    have hf : (Cmap f).f 1 edge = simplexChain ((endDomainPath Q i).comp orientedEdge) :=
      chainComplexMap_squareSimplexChain f orientedEdge
    have hg : (Cmap g).f 1 edge = simplexChain ((if i = 0
        then reverseChord (ContinuousMap.id ChordInterval) else ContinuousMap.id ChordInterval).comp
      orientedEdge) := chainComplexMap_squareSimplexChain g orientedEdge
    rw [← hf, ← hg]
    change ((Cmap f).f 1 ≫ windingPrismCochain η h) edge = ((Cmap g).f 1 ≫ windingPrismCochain η (k i)) edge
    rw [windingPrism_compare η f g h (k i) (hk i)]
  simp only [he, Fin.sum_univ_succ, Fin.succ_ne_zero, ite_false,
    ContinuousMap.id_comp]
  let a : ℤ := ((Cmap w).f 2 ≫ windingCocycle η) Q.fundamentalChain
  let b : ℤ := windingPrismCochain η (k 0)
    (simplexChain ((reverseChord (ContinuousMap.id ChordInterval)).comp orientedEdge))
  let c : ℤ := ∑ i : Fin n, windingPrismCochain η (k i.succ) (simplexChain orientedEdge)
  let d : ℤ := windingPrismCochain η (k 0) (simplexChain orientedEdge)
  change a + (b + c) - (b + d) = a + c - d
  omega

end SignedPolygon

end JainFirst.Floer

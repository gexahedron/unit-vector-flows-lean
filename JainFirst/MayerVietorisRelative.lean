module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Singular.Excision

/-!
# Comparing the Mayer–Vietoris and relative connecting maps

For an open cover by `U` and `V`, the Mayer–Vietoris connecting map factors through
`Hₙ(X, V)` and the inverse excision isomorphism to `Hₙ(U, U ∩ V)`. The comparison has
positive sign because the first component of the Mayer–Vietoris inclusion is the
chain map induced by `U ∩ V ⊆ U`.

At the chain level, project the middle term onto the chains in `U` and use the
cokernel property to obtain the map on the right. Naturality of the connecting
morphism gives the signed comparison on homology.
-/

public noncomputable section

open CategoryTheory Limits Topology

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {A B D W : SSet.{w}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ W} {b : D ⟶ W}
  (sq : IsPushout t l r b) [Mono t]

private abbrev F := (chainComplexFunctor.{w} C).obj R
private abbrev leftPair := SSetPair.of t
private abbrev mv := (sq.map (F R)).shortComplex

private theorem mv_fst_π :
    (mv R sq).f ≫ biprod.fst ≫ (leftPair (t := t)).chainComplexπ R = 0 := by
  change biprod.lift (chainComplexMap t R) (-chainComplexMap l R) ≫ biprod.fst ≫
    (SSetPair.of t).chainComplexπ R = 0
  erw [biprod.lift_fst_assoc]
  exact (SSetPair.of t).chainComplex_condition R

private def mvToLeftPair :
    mv R sq ⟶ (leftPair (t := t)).chainComplexShortComplex R := by
  let h := shortExact_mayerVietorisShortComplex R sq
  let : Epi (mv R sq).g := h.epi_g
  exact
    { τ₁ := 𝟙 _
      τ₂ := biprod.fst
      τ₃ := h.exact.desc (biprod.fst ≫ (leftPair (t := t)).chainComplexπ R) (mv_fst_π R sq)
      comm₁₂ := by
        change 𝟙 _ ≫ chainComplexMap t R =
          biprod.lift (chainComplexMap t R) (-chainComplexMap l R) ≫ biprod.fst
        simp only [Category.id_comp, biprod.lift_fst]
      comm₂₃ := (h.exact.g_desc _ (mv_fst_π R sq)).symm }

private theorem mvToLeftPair_δ (n m : ℕ) (h : m + 1 = n) :
    HomologicalComplex.homologyMap (mvToLeftPair R sq).τ₃ n ≫
      (leftPair (t := t)).homologyδ R n m h =
      mayerVietorisδ R sq n m h := by
  rw [mayerVietorisδ_def R sq n m h, SSetPair.homologyδ]
  have H := HomologicalComplex.HomologySequence.δ_naturality (mvToLeftPair R sq)
    (shortExact_mayerVietorisShortComplex R sq)
    ((leftPair (t := t)).shortExact_chainComplexShortComplex R) n m (by simpa using h)
  change _ ≫ HomologicalComplex.homologyMap (𝟙 _) m = _ at H
  rw [HomologicalComplex.homologyMap_id, Category.comp_id] at H
  exact H.symm

private theorem mvToLeftPair_τ₃_comp {Q : SSetPair.{w}} (φ : (leftPair (t := t)) ⟶ Q)
    (g : W ⟶ Q.right) (k : D ⟶ Q.left) (hr : r ≫ g = φ.right)
    (hb : b ≫ g = k ≫ Q.hom) :
    (mvToLeftPair R sq).τ₃ ≫ SSetPair.chainComplexMap φ R =
      chainComplexMap g R ≫ Q.chainComplexπ R := by
  let : Epi (mv R sq).g := (shortExact_mayerVietorisShortComplex R sq).epi_g
  apply (cancel_epi (mv R sq).g).mp
  rw [← Category.assoc, ← (mvToLeftPair R sq).comm₂₃]
  change (biprod.fst ≫ (leftPair (t := t)).chainComplexπ R) ≫ _ =
    biprod.desc (chainComplexMap r R) (chainComplexMap b R) ≫ _
  apply biprod.hom_ext'
  · erw [Category.assoc, biprod.inl_fst_assoc,
      biprod.inl_desc_assoc, ← Functor.map_comp_assoc, hr]
    exact (SSetPair.chainComplexπ_naturality R φ).symm
  · erw [Category.assoc, biprod.inr_fst_assoc, biprod.inr_desc_assoc,
      ← Functor.map_comp_assoc, hb, Functor.map_comp_assoc, Q.chainComplex_condition R]
    simp only [zero_comp, comp_zero]

end SSet

namespace TopCat

variable {X : TopCat.{w}} (U V : Set X)

/-- The relative pair of the first open set and the intersection. -/
abbrev openCoverLeftPair : TopPair.{w} :=
  TopPair.ofInclusion (Set.inter_subset_left (s := U) (t := V))

/-- The inclusion of `(U, U ∩ V)` into `(X, V)`. -/
def openCoverLeftExcisionMap : openCoverLeftPair U V ⟶ TopPair.ofSubset V :=
  TopPair.ofHom (ofHom (ContinuousMap.subtypeVal U))
    (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))) (by ext; rfl)

/-- The ambient component of excision is the inclusion of the first open set. -/
theorem openCoverLeftExcisionMap_fst :
    TopPair.Hom.fst (openCoverLeftExcisionMap U V) =
      ofHom (ContinuousMap.subtypeVal U) := by
  unfold openCoverLeftExcisionMap
  rfl

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {U V} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

include hU hV hUV in
/-- Excision identifies the relative homology of `(U, U ∩ V)` with that of `(X, V)`. -/
theorem isIso_singularHomologyMap_openCoverLeftExcisionMap (n : ℕ) :
    IsIso (TopPair.singularHomologyMap (openCoverLeftExcisionMap U V) R n) := by
  apply TopPair.isIso_singularHomologyMap_of_open_cover R (openCoverLeftExcisionMap U V)
    (Topology.IsEmbedding.subtypeVal (p := (· ∈ U))) ?_ ![U, V]
    (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV) _ n
  · intro x hx
    rw [TopPair.range_ofSubset_map] at hx
    exact ⟨⟨x.val, x.property, hx⟩, rfl⟩
  · intro i
    cases i using Fin.cases
    · right
      change U ⊆ Set.range (fun x : U => x.val)
      rw [Subtype.range_coe]
    · rename_i i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      left
      change V ⊆ Set.range (fun x : V => x.val)
      rw [Subtype.range_coe]

/-- The excision isomorphism of the first open set in the cover. -/
def openCoverLeftHomologyIso (n : ℕ) :
    (openCoverLeftPair U V).singularHomology R n ≅ (TopPair.ofSubset V).singularHomology R n :=
  @asIso _ _ _ _ (TopPair.singularHomologyMap (openCoverLeftExcisionMap U V) R n)
    (isIso_singularHomologyMap_openCoverLeftExcisionMap R hU hV hUV n)

/-- The forward direction of excision is induced by the inclusion of pairs. -/
theorem openCoverLeftHomologyIso_hom (n : ℕ) :
    (openCoverLeftHomologyIso R hU hV hUV n).hom =
      TopPair.singularHomologyMap (openCoverLeftExcisionMap U V) R n := by
  let : IsIso (TopPair.singularHomologyMap (openCoverLeftExcisionMap U V) R n) :=
    isIso_singularHomologyMap_openCoverLeftExcisionMap R hU hV hUV n
  unfold openCoverLeftHomologyIso
  exact asIso_hom _

private theorem mvToLeftPair_comp_excision (n : ℕ) :
    HomologicalComplex.homologyMap
        (SSet.mvToLeftPair R (isPushout_toSSet_inter_smallSingularSubcomplex U V)).τ₃ n ≫
      TopPair.singularHomologyMap (openCoverLeftExcisionMap U V) R n =
    SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R n ≫
      (TopPair.ofSubset V).singularHomologyπ R n := by
  let ι := (X.smallSingularSubcomplex ![U, V]).ι
  let φ := TopPair.toSSetPair.map (openCoverLeftExcisionMap U V)
  have hr := toSmallSingularSubcomplex_ι ![U, V] (Matrix.cons_val_zero U ![V]).superset
  have hb := toSmallSingularSubcomplex_ι ![U, V]
    ((Matrix.cons_val_one U ![V]).trans (Matrix.cons_val_zero V ![])).superset
  have h := SSet.mvToLeftPair_τ₃_comp R (isPushout_toSSet_inter_smallSingularSubcomplex U V)
    φ ι (𝟙 _) (hr.trans (by
      dsimp only [φ]
      rw [TopPair.toSSetPair_map_right, openCoverLeftExcisionMap]
      rfl)) (hb.trans (Category.id_comp _).symm)
  exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (fun f => HomologicalComplex.homologyMap f n) h).trans
      (HomologicalComplex.homologyMap_comp _ _ n))

/-- The Mayer–Vietoris connecting map is the relative connecting map of
`(U, U ∩ V)` after passing to `Hₙ(X, V)` and excising. -/
theorem mayerVietorisδ_eq_relativeδ
    (m : ℕ) :
    mayerVietorisδ R hU hV hUV (m + 1) m =
      (TopPair.ofSubset V).singularHomologyπ R (m + 1) ≫
        (openCoverLeftHomologyIso R hU hV hUV (m + 1)).inv ≫
          (openCoverLeftPair U V).singularHomologyδ R (m + 1) m := by
  let e := openCoverLeftHomologyIso R hU hV hUV (m + 1)
  let k := SSet.homologyMap (X.smallSingularSubcomplex ![U, V]).ι R (m + 1)
  let q := HomologicalComplex.homologyMap
    (SSet.mvToLeftPair R (isPushout_toSSet_inter_smallSingularSubcomplex U V)).τ₃ (m + 1)
  let eSmall := TauCeti.smallSingularHomologyIso R ![U, V] (hU.vecCons hV)
    ((U.iUnion_vecCons_pair V).trans hUV) (m + 1)
  have hk' : eSmall.hom = k := TauCeti.smallSingularHomologyIso_hom R ![U, V]
    (hU.vecCons hV) ((U.iUnion_vecCons_pair V).trans hUV) (m + 1)
  let : IsIso k := hk' ▸ eSmall.isIso_hom
  have hq : q ≫ e.hom = k ≫ (TopPair.ofSubset V).singularHomologyπ R (m + 1) := by
    unfold e openCoverLeftHomologyIso
    exact mvToLeftPair_comp_excision R (U := U) (V := V) (m + 1)
  apply (cancel_epi k).mp
  change k ≫ mayerVietorisδ R hU hV hUV (m + 1) m =
    k ≫ (TopPair.ofSubset V).singularHomologyπ R (m + 1) ≫ e.inv ≫
      (openCoverLeftPair U V).singularHomologyδ R (m + 1) m
  erw [← Category.assoc k, ← hq, Category.assoc, Iso.hom_inv_id_assoc]
  exact (homologyMap_ι_comp_mayerVietorisδ R hU hV hUV (m + 1) m).trans
    (SSet.mvToLeftPair_δ R _ (m + 1) m rfl).symm

end TopCat

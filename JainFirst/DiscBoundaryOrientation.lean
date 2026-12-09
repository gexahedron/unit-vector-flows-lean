module

public import JainFirst.DiscBoundaryWinding
import JainFirst.MayerVietorisRelative
public import TauCeti.AlgebraicTopology.Singular.Circle

/-!
# The sign of the standard two-disc generator

The standard sphere generator uses the complement of the last basis vector as the
first open set in Mayer–Vietoris. The lower semicircle runs from west to east in
this set, so the counterclockwise circuit has boundary east minus west.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric Set TauCeti
open TauCeti.HurewiczOne
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

private abbrev chains (X : TopCat.{0}) := (singularChains ℤ).obj X

private theorem relPathClass {P : TopPair.{0}} (f : C(I, P.fst)) (a b : P.snd)
    (ha : f 0 = P.map a) (hb : f 1 = P.map b) :
    ∃ c : (P.singularChainComplex Zₘ).cycles 1,
      ((P.singularChainComplex Zₘ).iCycles 1).hom c =
        ((P.singularChainComplexπ Zₘ).f 1).hom (pathChain ℤ f) ∧
      (P.singularHomologyδ Zₘ 1 0).hom
        (((P.singularChainComplex Zₘ).homologyπ 1).hom c) =
          (singularHomology₀Section Zₘ b).hom 1 - (singularHomology₀Section Zₘ a).hom 1 := by
  let Q := TopPair.toSSetPair.obj P
  let s := TauCeti.TopCat.simplex₁ f
  let v (x : P.snd) := TopCat.toSSetObj₀Equiv.symm x
  have h₀ : Q.right.δ 1 s = Q.hom.app _ (v a) := by
    change (TopCat.toSSet.obj P.fst).δ 1 (TauCeti.TopCat.simplex₁ f) =
      (TopCat.toSSet.map P.map).app _ (v a)
    rw [TauCeti.TopCat.δ_one_simplex₁, ha]
    exact (TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm _ _).symm
  have h₁ : Q.right.δ 0 s = Q.hom.app _ (v b) := by
    change (TopCat.toSSet.obj P.fst).δ 0 (TauCeti.TopCat.simplex₁ f) =
      (TopCat.toSSet.map P.map).app _ (v b)
    rw [TauCeti.TopCat.δ_zero_simplex₁, hb]
    exact (TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm _ _).symm
  let l := (Q.chainComplex Zₘ).liftCycles
    (Q.right.ιChainComplex s ≫ (Q.chainComplexπ Zₘ).f 1) 0
      (by simp) (SSetPair.relClass₁_cycle Zₘ Q s (v a) (v b) h₀ h₁)
  refine ⟨l.hom 1, ?_, ?_⟩
  · have he : l ≫ (Q.chainComplex Zₘ).iCycles 1 =
        Q.right.ιChainComplex s ≫ (Q.chainComplexπ Zₘ).f 1 :=
      HomologicalComplex.liftCycles_i _ _ _ _ _
    exact ConcreteCategory.congr_hom he (1 : ℤ)
  · have he := SSetPair.relClass₁_homologyδ Zₘ Q s (v a) (v b) h₀ h₁
    rw [SSetPair.relClass₁_eq] at he
    change (l ≫ (Q.chainComplex Zₘ).homologyπ 1) ≫ Q.homologyδ Zₘ 1 0 =
      SSet.ιHomology₀ Zₘ (v b) - SSet.ιHomology₀ Zₘ (v a) at he
    rw [singularHomology₀Section_def, singularHomology₀Section_def]
    exact ConcreteCategory.congr_hom he (1 : ℤ)

private theorem mayerVietoris_loopOfTwoPaths {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (a b : ↥(U ∩ V))
    (α : Path (⟨a.val, a.property.1⟩ : U) ⟨b.val, b.property.1⟩)
    (β : Path (⟨b.val, b.property.2⟩ : V) ⟨a.val, a.property.2⟩) :
    (TopCat.mayerVietorisδ Zₘ hU hV hUV 1 0).hom
        (loopSingularHomologyClass (X := X)
          ((α.map continuous_subtype_val).trans (β.map continuous_subtype_val))) =
      (singularHomology₀Section Zₘ b).hom 1 - (singularHomology₀Section Zₘ a).hom 1 := by
  let P := TopCat.openCoverLeftPair U V
  let Q := TopPair.ofSubset V
  let e := TopCat.openCoverLeftHomologyIso Zₘ hU hV hUV 1
  let i := TopCat.openCoverLeftExcisionMap U V
  let p := α.map continuous_subtype_val
  let q := β.map continuous_subtype_val
  let w := pathChain ℤ p.toContinuousMap + pathChain ℤ q.toContinuousMap
  have hw : (chains X).d 1 0 w = 0 := by
    rw [show w = _ + _ from rfl, map_add, singularChains_d_pathChain, singularChains_d_pathChain]
    simp only [Path.coe_toContinuousMap, Path.target, Path.source]
    abel
  let z := (chains X).moduleCatCyclesMk w 0 (by simp) hw
  have hz : ((chains X).iCycles 1).hom z = w :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  have hclass : loopSingularHomologyClass (X := X) (p.trans q) =
      ((chains X).homologyπ 1).hom z := by
    rw [loopSingularHomologyClass_def, loopClass_def]
    have h : w ∈ cycles₁ X := mem_cycles₁ hw
    have hh : H₁.mk ⟨_, pathChain_mem_cycles₁ (p.trans q)⟩ = H₁.mk ⟨w, h⟩ := by
      apply (H₁.mk_eq_mk_iff _ _).2
      rw [show pathChain ℤ (p.trans q).toContinuousMap - w =
          -(pathChain ℤ p.toContinuousMap + pathChain ℤ q.toContinuousMap -
            pathChain ℤ (p.trans q).toContinuousMap) by dsimp [w]; abel]
      exact neg_mem (pathChain_add_sub_trans_mem_boundaries₁ p q)
    erw [hh]
    exact H₁AddEquivHomology_mk _ _ hz
  obtain ⟨zU, hzU, hzUδ⟩ := relPathClass (P := P) α.toContinuousMap a b
    α.source α.target
  let qπ : chains X ⟶ Q.singularChainComplex Zₘ := Q.singularChainComplexπ Zₘ
  let qι : P.singularChainComplex Zₘ ⟶ Q.singularChainComplex Zₘ :=
    TopPair.singularChainComplexMap i Zₘ
  have hcycle : HomologicalComplex.cyclesMap qπ 1 z =
      HomologicalComplex.cyclesMap qι 1 zU := by
    apply (Q.singularChainComplex Zₘ).moduleCat_iCycles_injective 1
    simp only [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hz, hzU]
    let aInc : TopCat.of ↥U ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal U)
    let bInc : TopCat.of ↥V ⟶ X := TopCat.ofHom (ContinuousMap.subtypeVal V)
    let αmap := (singularChains ℤ).map aInc
    let βmap := (singularChains ℤ).map bInc
    have hα : αmap.f 1 (pathChain ℤ α.toContinuousMap) = pathChain ℤ p.toContinuousMap :=
      singularChains_map_f_pathChain aInc α.toContinuousMap
    have hβ : βmap.f 1 (pathChain ℤ β.toContinuousMap) = pathChain ℤ q.toContinuousMap :=
      singularChains_map_f_pathChain bInc β.toContinuousMap
    have hb : Q.map = bInc := TopPair.ofSubset_map V
    have hβzero : βmap ≫ qπ = 0 := by
      have hz := TopPair.chainComplexMap_comp_singularChainComplexπ Q Zₘ
      change (singularChains ℤ).map Q.map ≫ qπ = 0 at hz
      exact (congrArg (fun g : TopCat.of ↥V ⟶ X ↦ (singularChains ℤ).map g ≫ qπ)
        hb).symm.trans hz
    have hβ' : qπ.f 1 (pathChain ℤ q.toContinuousMap) = 0 := by
      refine (congrArg (fun v : ↥((chains X).X 1) ↦ (qπ.f 1).hom v) hβ.symm).trans ?_
      refine (ModuleCat.comp_apply (βmap.f 1) (qπ.f 1) _).symm.trans ?_
      rw [← HomologicalComplex.comp_f, hβzero]
      rfl
    have ha : TopPair.Hom.fst i = aInc := TopCat.openCoverLeftExcisionMap_fst U V
    have hc : P.singularChainComplexπ Zₘ ≫ qι = αmap ≫ qπ := by
      refine (TopPair.singularChainComplexπ_pair_naturality i Zₘ).symm.trans ?_
      exact congrArg (fun g : TopCat.of ↥U ⟶ X ↦ (singularChains ℤ).map g ≫ qπ) ha
    change (qπ.f 1) w = (qι.f 1) ((P.singularChainComplexπ Zₘ).f 1
      (pathChain ℤ α.toContinuousMap))
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, hc, HomologicalComplex.comp_f,
      ModuleCat.comp_apply]
    change qπ.f 1 w = qπ.f 1 (αmap.f 1 (pathChain ℤ α.toContinuousMap))
    refine (map_add (qπ.f 1).hom _ _).trans ?_
    rw [hβ', add_zero]
    exact congrArg (fun v : ↥((chains X).X 1) ↦ (qπ.f 1).hom v) hα.symm
  have hmap : Q.singularHomologyπ Zₘ 1 (loopSingularHomologyClass (X := X) (p.trans q)) =
      e.hom (((P.singularChainComplex Zₘ).homologyπ 1).hom zU) := by
    rw [hclass, TopCat.openCoverLeftHomologyIso_hom]
    change (HomologicalComplex.homologyMap qπ 1)
        (((chains X).homologyπ 1).hom z) =
      (HomologicalComplex.homologyMap qι 1) (((P.singularChainComplex Zₘ).homologyπ 1).hom zU)
    rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality,
      ModuleCat.comp_apply, hcycle]
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality]
    rfl
  erw [TopCat.mayerVietorisδ_eq_relativeδ, ModuleCat.comp_apply, ModuleCat.comp_apply,
    hmap, Iso.hom_inv_id_apply]
  exact hzUδ

private abbrev S : TopCat.{0} := TopCat.of (sphere (0 : ℂ) 1)

private abbrev H (n : ℕ) := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Zₘ

private def liftedComplexCoordinates :
    EuclideanSpace ℝ (ULift.{0} (Fin 2)) ≃ₗᵢ[ℝ] ℂ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.ulift :
    ULift.{0} (Fin 2) ≃ Fin 2)).trans Complex.orthonormalBasisOneI.repr.symm

private abbrev basisLift : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 2))) :=
  (EuclideanSpace.basisFun _ ℝ).reindex Equiv.ulift

private theorem liftedComplexCoordinates_basis (i : Fin 2) :
    liftedComplexCoordinates (basisLift i) = Complex.orthonormalBasisOneI i := by
  unfold liftedComplexCoordinates
  rw [LinearIsometryEquiv.trans_apply, ← OrthonormalBasis.repr_symm_single]
  apply congrArg Complex.orthonormalBasisOneI.repr.symm
  ext j
  simp [basisLift, EuclideanSpace.basisFun_apply]

private def stdCircleGenerator : ↥((H 1).obj S) :=
  (reducedSingularHomologyι Zₘ 1).app S
    ((reducedSingularHomologySphereIso Zₘ Complex.orthonormalBasisOneI).inv 1)

private theorem standardCircleGenerator_eq :
    (Circle.singularHomologyOneIso Zₘ).inv (1 : ℤ) = stdCircleGenerator := by
  let e : TopCat.sphere.{0} 1 ⟶ TopCat.of
      (sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin 2))) 1) :=
    TopCat.ofHom (diskBoundaryHomeomorph.{0} 2).toHomotopyEquiv.toFun
  let f := liftedComplexCoordinates.toLinearIsometry
  let g : TopCat.of (sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin 2))) 1) ⟶
      TopCat.of Circle := TopCat.ofHom ⟨f.unitSphereMap, f.continuous_unitSphereMap⟩
  have hs : sphereOneIsoCircleUnlifted.hom = e ≫ g := by
    apply TopCat.ext
    intro x
    apply Circle.ext
    rw [sphereOneIsoCircleUnlifted_hom_apply, EuclideanSpace.coe_sphereHomeomorphCircle_apply]
    rw [show (e ≫ g) x = g (e x) from rfl]
    have he (x : TopCat.sphere.{0} 1) : e x = diskBoundaryHomeomorph 2 x := rfl
    have hg (y : TopCat.of (sphere (0 : EuclideanSpace ℝ (ULift.{0} (Fin 2))) 1)) :
        (g y : ℂ) = f y.val := LinearIsometry.coe_unitSphereMap_apply f y
    rw [hg, he]
    rw [coe_diskBoundaryHomeomorph_apply]
    change _ = Complex.orthonormalBasisOneI.repr.symm _
    congr 1
  let F := reducedSingularHomologyFunctor Zₘ 1
  let e₁ : F.obj (TopCat.of Circle) ≅ Zₘ :=
    reducedSingularHomologySphereIso Zₘ Complex.orthonormalBasisOneI
  let e₂ := reducedSingularHomologyTopCatSphereIso Zₘ 1
  have h : F.map sphereOneIsoCircleUnlifted.hom ≫ e₁.hom = e₂.hom := by
    rw [hs, Functor.map_comp, Category.assoc]
    exact congrArg (F.map e ≫ ·)
      (reducedSingularHomologySphereIso_hom_naturality Zₘ basisLift
        Complex.orthonormalBasisOneI f liftedComplexCoordinates_basis) |>.trans
      (reducedSingularHomologyTopCatSphereIso_hom Zₘ 1).symm
  have h' : e₂.inv ≫ F.map sphereOneIsoCircleUnlifted.hom = e₁.inv := by
    apply (cancel_mono e₁.hom).1
    rw [Category.assoc, h, Iso.inv_hom_id, Iso.inv_hom_id]
  have hn := (reducedSingularHomologyι Zₘ 1).naturality sphereOneIsoCircleUnlifted.hom
  erw [Circle.singularHomologyOneIso_inv, ← hn, ← Category.assoc, h']
  rfl

private abbrev north : sphere (0 : ℂ) 1 :=
  ⟨Complex.orthonormalBasisOneI (Fin.last 1), by simp⟩

private theorem north_coe : (north : ℂ) = Complex.I := by
  simp [Complex.coe_orthonormalBasisOneI]

private abbrev upperArc : Set S := {(-north)}ᶜ
private abbrev lowerArc : Set S := {north}ᶜ

private abbrev equatorPoint :
    sphere (0 : (ℝ ∙ (north : ℂ))ᗮ) 1 :=
  ⟨(Complex.orthonormalBasisOneI.orthogonalLast 0), by simp⟩

private theorem lowerUpperCover : lowerArc ∪ upperArc = Set.univ :=
  compl_singleton_union_compl_singleton_neg one_ne_zero north

private abbrev meridianBoundary : (H 1).obj S ⟶ (H 0).obj (TopCat.of ↥(lowerArc ∩ upperArc)) :=
  TopCat.mayerVietorisδ Zₘ (X := S)
    (U := lowerArc) (V := upperArc) isOpen_compl_singleton isOpen_compl_singleton
    lowerUpperCover 1 0

private abbrev equatorSpace : TopCat.{0} :=
  TopCat.of (sphere (0 : (ℝ ∙ (north : ℂ))ᗮ) 1)

private abbrev eqProjection : TopCat.of ↥(lowerArc ∩ upperArc) ⟶ equatorSpace :=
  TopCat.ofHom (equatorHomotopyEquiv north).toFun

private theorem projectedMeridianBoundary :
    (reducedSingularHomologyι Zₘ 1).app S ≫
        meridianBoundary ≫ (H 0).map eqProjection =
      (reducedSingularHomologySphereSuccIso Zₘ north 0).hom ≫
        (reducedSingularHomologyι Zₘ 0).app _ := by
  rw [reducedSingularHomologySphereSuccIso_hom]
  simp only [Category.assoc]
  rw [(reducedSingularHomologyι Zₘ 0).naturality]
  congr 1
  rw [← Category.assoc, TopCat.reducedMayerVietorisδ_comp_ι]

private theorem projectedBoundary_stdCircleGenerator :
    (meridianBoundary ≫ (H 0).map eqProjection) stdCircleGenerator =
      (singularHomology₀Section Zₘ (X := equatorSpace) (-equatorPoint)).hom 1 -
        (singularHomology₀Section Zₘ (X := equatorSpace) equatorPoint).hom 1 := by
  let e := reducedSingularHomologySphereSuccIso Zₘ north 0
  let e₀ := reducedSingularHomologySphereZeroIso Zₘ
    (show Module.finrank ℝ (ℝ ∙ (north : ℂ))ᗮ = 1 by
      simpa using Module.finrank_eq_card_basis
        Complex.orthonormalBasisOneI.orthogonalLast.toBasis) equatorPoint
  have h := ConcreteCategory.congr_hom projectedMeridianBoundary
    ((reducedSingularHomologySphereIso Zₘ Complex.orthonormalBasisOneI).inv 1)
  refine h.trans ?_
  rw [reducedSingularHomologySphereIso_succ, reducedSingularHomologySphereIso_zero]
  change (e.hom ≫ (reducedSingularHomologyι Zₘ 0).app _) ((e ≪≫ e₀).inv 1) = _
  rw [← ModuleCat.comp_apply, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom (reducedSingularHomologySphereZeroIso_inv_ι
    Zₘ _ equatorPoint) (1 : ℤ)

private abbrev east : ↥(lowerArc ∩ upperArc) := (equatorHomotopyEquiv north).symm equatorPoint
private abbrev west : ↥(lowerArc ∩ upperArc) := (equatorHomotopyEquiv north).symm (-equatorPoint)

private theorem east_val : east.val = (1 : Circle) := by
  apply Subtype.ext
  change (((equatorHomotopyEquiv north).symm equatorPoint).val : ℂ) = 1
  rw [coe_equatorHomotopyEquiv_symm_apply, OrthonormalBasis.coe_orthogonalLast_apply]
  simp [Complex.coe_orthonormalBasisOneI]

private theorem west_val : west.val = (-1 : Circle) := by
  apply Subtype.ext
  change (((equatorHomotopyEquiv north).symm (-equatorPoint)).val : ℂ) = -1
  rw [coe_equatorHomotopyEquiv_symm_apply, coe_neg_sphere, Submodule.coe_neg,
    OrthonormalBasis.coe_orthogonalLast_apply]
  simp [Complex.coe_orthonormalBasisOneI]

private theorem circle_exp_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  simpa only [Circle.coe_exp, Circle.coe_neg, Circle.coe_one] using Complex.exp_pi_mul_I

private def upperHalf (t : I) : Circle := Circle.exp (Real.pi * (t : ℝ))

private theorem upperHalf_mem (t : I) : upperHalf t ∈ upperArc := by
  intro ht
  have hn : 0 ≤ Complex.im (upperHalf t : ℂ) := by
    rw [upperHalf, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    simpa using Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.property.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
  have he : (upperHalf t : Circle) = -north := ht
  rw [he, coe_neg_sphere, north_coe, Complex.neg_im, Complex.I_im] at hn
  linarith

private theorem lowerHalf_mem (t : I) : -(upperHalf t) ∈ lowerArc := by
  intro h
  have h' : -(upperHalf t) = north := h
  have := congrArg Neg.neg h'
  exact upperHalf_mem t (mem_singleton_iff.2 (by simpa using this))

private def upperPath :
    Path (⟨east.val, east.property.2⟩ : upperArc) ⟨west.val, west.property.2⟩ where
  toFun t := ⟨upperHalf t, upperHalf_mem t⟩
  continuous_toFun := (Circle.exp.continuous.comp
    (continuous_const.mul continuous_subtype_val)).subtype_mk _
  source' := Subtype.ext (by simp [upperHalf, east_val])
  target' := Subtype.ext (by simp [upperHalf, west_val, circle_exp_pi])

private def lowerPath :
    Path (⟨west.val, west.property.1⟩ : lowerArc) ⟨east.val, east.property.1⟩ where
  toFun t := ⟨-(upperHalf t), lowerHalf_mem t⟩
  continuous_toFun := ((Circle.exp.continuous.comp
    (continuous_const.mul continuous_subtype_val)).neg).subtype_mk _
  source' := Subtype.ext (by simp [upperHalf, west_val])
  target' := Subtype.ext (by simp [upperHalf, east_val, circle_exp_pi])

private theorem expLoop_apply_eq_twoHalves (t : I) :
    ((upperPath.map continuous_subtype_val).trans (lowerPath.map continuous_subtype_val)) t =
      Circle.expLoop t := by
  rw [Path.trans_apply, Circle.expLoop_apply]
  split_ifs with h
  · change Circle.exp (Real.pi * (2 * (t : ℝ))) = _
    congr 1
    ring
  · change -Circle.exp (Real.pi * (2 * (t : ℝ) - 1)) = _
    rw [← neg_one_mul (Circle.exp _), ← circle_exp_pi, ← Circle.exp_add]
    congr 1
    ring

private theorem loopSingularHomologyClass_trans_comm {X : TopCat.{0}} {a b : X}
    (p : Path a b) (q : Path b a) :
    loopSingularHomologyClass (p.trans q) = loopSingularHomologyClass (q.trans p) := by
  rw [loopSingularHomologyClass_def, loopSingularHomologyClass_def]
  congr 1
  apply (loopClass_eq_iff _ _).2
  have h := sub_mem (pathChain_add_sub_trans_mem_boundaries₁ q p)
    (pathChain_add_sub_trans_mem_boundaries₁ p q)
  convert h using 1
  abel

private theorem positiveCircuit_eq_neg_stdCircleGenerator :
    loopSingularHomologyClass (X := S) Circle.expLoop = -stdCircleGenerator := by
  let proj : (H 1).obj S ⟶ (H 0).obj _ := meridianBoundary ≫ (H 0).map eqProjection
  let incl := (reducedSingularHomologyι Zₘ 1).app S
  have hm : Mono (incl ≫ proj) := by
    change Mono ((reducedSingularHomologyι Zₘ 1).app S ≫
      meridianBoundary ≫ (H 0).map eqProjection)
    rw [projectedMeridianBoundary]
    infer_instance
  have hi : IsIso incl := by
    unfold incl
    rw [← reducedSingularHomologySuccIso_hom Zₘ 0, ← Iso.app_hom]
    infer_instance
  have hp : Mono proj := by
    refine ⟨fun f g h ↦ ?_⟩
    have hh : (f ≫ inv incl) ≫ (incl ≫ proj) = (g ≫ inv incl) ≫ (incl ≫ proj) := by
      simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using h
    exact (cancel_mono (inv incl)).1 ((cancel_mono (incl ≫ proj)).1 hh)
  apply (ModuleCat.mono_iff_injective proj).1 hp
  rw [map_neg]
  have hc : loopSingularHomologyClass (X := S) Circle.expLoop =
      loopSingularHomologyClass ((lowerPath.map continuous_subtype_val).trans
        (upperPath.map continuous_subtype_val)) := by
    refine (?_ : _ = loopSingularHomologyClass ((upperPath.map continuous_subtype_val).trans
      (lowerPath.map continuous_subtype_val))).trans (loopSingularHomologyClass_trans_comm _ _)
    exact congrArg (H₁AddEquivHomology (TopCat.of Circle))
      (loopClass_eq_of_apply_eq _ _ fun t ↦ (expLoop_apply_eq_twoHalves t).symm)
  change proj (loopSingularHomologyClass (X := S) Circle.expLoop) =
    -proj stdCircleGenerator
  have h := mayerVietoris_loopOfTwoPaths (U := lowerArc) (V := upperArc)
    isOpen_compl_singleton isOpen_compl_singleton lowerUpperCover west east lowerPath upperPath
  rw [hc, show proj = meridianBoundary ≫ (H 0).map eqProjection from rfl,
    projectedBoundary_stdCircleGenerator, ModuleCat.comp_apply]
  erw [h]
  rw [map_sub, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    singularHomology₀Section_naturality, singularHomology₀Section_naturality]
  have he := (equatorHomotopyEquiv north).right_inv
  have hE : Joined (eqProjection east) equatorPoint := ⟨he.some.evalAt equatorPoint⟩
  have hW : Joined (eqProjection west) (-equatorPoint) := ⟨he.some.evalAt (-equatorPoint)⟩
  rw [singularHomology₀Section_eq_of_joined Zₘ (X := equatorSpace) hE,
    singularHomology₀Section_eq_of_joined Zₘ (X := equatorSpace) hW, neg_sub]

/-- The forward exponential loop is the negative of the standard sphere generator on the
complex circle. -/
theorem loopSingularHomologyClass_expLoop_eq_neg_standard :
    loopSingularHomologyClass (X := TopCat.of Circle) Circle.expLoop =
      -(Circle.singularHomologyOneIso Zₘ).inv (1 : ℤ) := by
  rw [standardCircleGenerator_eq]
  exact positiveCircuit_eq_neg_stdCircleGenerator

/-- The boundary of the standard two-disc generator is the clockwise circuit. -/
theorem diskBoundaryCircuit_eq_neg_standardBoundary :
    diskBoundaryCircuit =
      -((diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1).hom
        ((singularHomologyDiskBoundaryPairIso Zₘ 2).inv (1 : ℤ)) := by
  rw [diskBoundaryCircuit_def, loopSingularHomologyClass_expLoop_eq_neg_standard, map_neg]
  apply congrArg Neg.neg
  have h :
      (Circle.singularHomologyOneIso Zₘ).inv ≫ (H 1).map sphereOneIsoCircleUnlifted.inv =
      (singularHomologyDiskBoundaryPairIso Zₘ 2).inv ≫
        (diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1 := by
    rw [Circle.singularHomologyOneIso_inv,
      singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ Zₘ 1]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]
    rw [(H 1).map_id, Category.comp_id]
    rfl
  exact ConcreteCategory.congr_hom h (1 : ℤ)

/-- The complex-oriented two-disc class is the negative of Tau Ceti's standard class. -/
theorem complexOrientedDiskClass_eq_neg_standard :
    complexOrientedDiskClass = -(singularHomologyDiskBoundaryPairIso Zₘ 2).inv (1 : ℤ) := by
  let δ := (diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1
  have : IsIso δ := isIso_diskBoundaryConnectingTwo
  apply (ModuleCat.mono_iff_injective δ).1 inferInstance
  rw [map_neg]
  exact singularHomologyδ_complexOrientedDiskClass.trans diskBoundaryCircuit_eq_neg_standardBoundary

end JainFirst

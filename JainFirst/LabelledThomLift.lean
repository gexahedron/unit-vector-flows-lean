module

public import JainFirst.LabelledThomChainMap
public import JainFirst.StripRelativeClassSquareCore
public import TauCeti.Topology.VectorBundle.Smul
import all JainFirst.LabelledThomChainMap
import all JainFirst.RelativeEvaluationCore
import all JainFirst.DeterminantSquareDisk
import all TauCeti.Topology.VectorBundle.EulerClass
import all TauCeti.Topology.Category.TopPair
import all Mathlib.AlgebraicTopology.SingularHomology.Basic
import all TauCeti.AlgebraicTopology.Singular.Relative

/-!
# Actual lifts of labelled chains to the determinant line

The canonical labelled Thom map can be computed from an actual chain in the
total space whose projection is the ambient chain and whose boundary is the
given boundary-section chain. Fibrewise radial contraction proves the
comparison directly at chain level.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory CategoryTheory.Limits HomologicalComplex
  HomologicalComplex.homotopyCofiber TauCeti
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ

variable {X : TopCat.{0}} {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)

local instance labelledThomLift_realModule : ∀ x, Module ℝ (C.Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
local instance labelledThomLift_scalarTower : ∀ x, IsScalarTower ℝ ℂ (C.Fiber x) := fun _ ↦
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
local instance labelledThomLift_realVectorBundle : VectorBundle ℝ ℂ C.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ C.Fiber

set_option quotPrecheck false in
local notation "V" => (thomPair ℂ C.Fiber).fst
local notation "T" => thomPair ℂ C.Fiber
set_option quotPrecheck false in
local notation "S" => (singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj Zₘ

/-- Projection from the actual total space of the line. -/
def lineBundleProjection : V ⟶ X :=
  TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj ℂ C.Fiber⟩

/-- Radial contraction of the entire line bundle onto its zero section. -/
def lineBundleRadialHomotopy :
    TopCat.Homotopy (lineBundleProjection C ≫ zeroSectionHom ℂ C.Fiber) (𝟙 V) where
  toFun p := TotalSpace.mk' ℂ p.2.proj ((p.1 : ℝ) • p.2.2)
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).smul_totalSpace continuous_snd
  map_zero_left v := by
    change (⟨v.proj, (0 : ℝ) • v.2⟩ : C.TotalSpace) = ⟨v.proj, 0⟩
    rw [zero_smul]
  map_one_left v := by
    change (⟨v.proj, (1 : ℝ) • v.2⟩ : C.TotalSpace) = v
    rw [one_smul]
    cases v
    rfl

variable {ι : Type} (L : ι → Set X)
  (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

/-- The literal chain map that evaluates the boundary section on each label. -/
def labelledSectionChainMap : labelledChains X L ⟶ Cₛ V :=
  Sigma.desc fun j ↦ labelSingularInclusion L j ≫
    (S).map (TopCat.ofHom ⟨fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace), hsec j⟩)

@[reassoc]
theorem side_labelledSectionChainMap (j : ι) (n : ℕ) :
    PolygonClass.side L j n ≫ (labelledSectionChainMap C L sec hsec).f n =
      (labelSingularInclusion L j).f n ≫
        ((S).map (TopCat.ofHom ⟨fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace), hsec j⟩)).f n := by
  rw [PolygonClass.side, ← comp_f, labelledSectionChainMap, Sigma.ι_comp_desc]
  rfl

/-- Each section prism is the restriction of the radial prism of the total
space. This comparison uses naturality of the actual singular homotopies. -/
theorem sectionLabelNullHomotopy_radial (j : ι) (n m : ℕ)
    (z : (Cₛ (TopCat.of (L j))).X n) :
    (sectionLabelNullHomotopy L C sec hsec hnonzero j).hom n m z =
      ((T).singularChainComplexπ Zₘ).f m
        (((lineBundleRadialHomotopy C).singularChainComplexFunctorObjMap Zₘ).hom n m
          (((S).map (TopCat.ofHom
            ⟨fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace), hsec j⟩)).f n
              ((labelSingularInclusion L j).f n z))) := by
  have h := toSSet_chainHomotopy_comm (zeroSectionHomotopy (hsec j))
    (lineBundleRadialHomotopy C)
    (TopCat.ofHom ⟨fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace), hsec j⟩) (𝟙 V)
    (fun _ _ ↦ rfl) n m ((labelSingularInclusion L j).f n z)
  simp only [SSet.chainComplexMap, CategoryTheory.Functor.map_id, id_f, ModuleCat.id_apply] at h
  simp only [sectionLabelNullHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom,
    Homotopy.compRight_hom, Homotopy.compLeft_hom, Pi.zero_apply, zero_add, add_zero,
    ModuleCat.comp_apply]
  exact congrArg (fun y ↦ ((T).singularChainComplexπ Zₘ).f m y) h.symm

/-- The assembled labelled prism is the universal radial prism applied to
the actual boundary-section chain. -/
theorem labelledNullHomotopy_radial (n m : ℕ) :
    (labelledNullHomotopy L (zeroSectionRelativeChainMap C)
      (sectionLabelNullHomotopy L C sec hsec hnonzero)).hom n m =
      (labelledSectionChainMap C L sec hsec).f n ≫
        ((lineBundleRadialHomotopy C).singularChainComplexFunctorObjMap Zₘ).hom n m ≫
          ((T).singularChainComplexπ Zₘ).f m := by
  apply labelledChain_side_ext L n
  intro j
  rw [side_labelledSectionChainMap_assoc]
  change PolygonClass.side L j n ≫ labelledChainComponent L n _ = _
  rw [side_labelledChainComponent]
  ext z
  exact sectionLabelNullHomotopy_radial C L sec hsec hnonzero j n m z

/-- A literal total-space lift computes the canonical labelled Thom image
modulo boundaries. Its two hypotheses are chain identities, not an equality
of homology evaluations. -/
theorem labelledThomChainMap_of_totalSpaceLift
    (c : (Cₛ X).X 2) (l : (labelledChains X L).X 1) (z : (Cₛ V).X 2)
    (hproj : ((S).map (lineBundleProjection C)).f 2 z = c)
    (hbdry : (Cₛ V).d 2 1 z = (labelledSectionChainMap C L sec hsec).f 1 l) :
    (Cᵣ T).pOpcycles 2
        ((labelledThomChainMap L C sec hsec hnonzero).f 2
          (inrX (labelledInclusion X L) 2 c -
            inlX (labelledInclusion X L) 1 2 (by simp) l)) =
      (Cᵣ T).pOpcycles 2 (((T).singularChainComplexπ Zₘ).f 2 z) := by
  let H : Homotopy
      (SSet.chainComplexMap (TopCat.toSSet.map
        (lineBundleProjection C ≫ zeroSectionHom ℂ C.Fiber)) Zₘ)
      (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 V)) Zₘ) :=
    (lineBundleRadialHomotopy C).singularChainComplexFunctorObjMap Zₘ
  have h := homotopy_apply_succ H 1 z
  have hz : ((S).map (lineBundleProjection C ≫ zeroSectionHom ℂ C.Fiber)).f 2 z =
      ((S).map (zeroSectionHom ℂ C.Fiber)).f 2 c := by
    rw [Functor.map_comp, comp_f, ModuleCat.comp_apply, hproj]
  change ((S).map (lineBundleProjection C ≫ zeroSectionHom ℂ C.Fiber)).f 2 z =
    H.hom 1 2 ((Cₛ V).d 2 1 z) + (Cₛ V).d 3 2 (H.hom 2 3 z) +
      (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 V)) Zₘ).f 2 z at h
  rw [hz, hbdry] at h
  simp only [SSet.chainComplexMap, CategoryTheory.Functor.map_id, id_f, ModuleCat.id_apply] at h
  rw [labelledThomChainMap_twoChain, labelledNullHomotopy_radial]
  change (Cᵣ T).pOpcycles 2
    (((T).singularChainComplexπ Zₘ).f 2
        (((S).map (zeroSectionHom ℂ C.Fiber)).f 2 c) -
      ((T).singularChainComplexπ Zₘ).f 2
        (H.hom 1 2 ((labelledSectionChainMap C L sec hsec).f 1 l))) = _
  rw [h, map_add, map_add]
  have hp : (Cᵣ T).pOpcycles 2
      (((T).singularChainComplexπ Zₘ).f 2 ((Cₛ V).d 3 2 (H.hom 2 3 z))) = 0 := by
    have hq : (Cₛ V).d 3 2 ≫ ((T).singularChainComplexπ Zₘ).f 2 ≫
        (Cᵣ T).pOpcycles 2 = 0 := by
      have hh := congrArg (· ≫ (Cᵣ T).pOpcycles 2)
        (((T).singularChainComplexπ Zₘ).comm 3 2).symm
      simpa only [Category.assoc, d_pOpcycles, comp_zero, TopPair.toSSetPair_obj_right] using hh
    exact ConcreteCategory.congr_hom hq (H.hom 2 3 z)
  rw [show ((T).singularChainComplexπ Zₘ).f 2
        (H.hom 1 2 ((labelledSectionChainMap C L sec hsec).f 1 l)) +
          ((T).singularChainComplexπ Zₘ).f 2 ((Cₛ V).d 3 2 (H.hom 2 3 z)) +
          ((T).singularChainComplexπ Zₘ).f 2 z -
          ((T).singularChainComplexπ Zₘ).f 2
            (H.hom 1 2 ((labelledSectionChainMap C L sec hsec).f 1 l)) =
        ((T).singularChainComplexπ Zₘ).f 2 ((Cₛ V).d 3 2 (H.hom 2 3 z)) +
          ((T).singularChainComplexπ Zₘ).f 2 z by abel,
    map_add, hp, zero_add]

/-- The same actual lift formula on the labelled quotient itself. -/
theorem labelledThomOpclass_of_totalSpaceLift
    (c : (Cₛ X).X 2) (l : (labelledChains X L).X 1) (z : (Cₛ V).X 2)
    (hproj : ((S).map (lineBundleProjection C)).f 2 z = c)
    (hbdry : (Cₛ V).d 2 1 z = (labelledSectionChainMap C L sec hsec).f 1 l) :
    opcyclesMap (labelledThomChainMap L C sec hsec hnonzero) 2
        (PolygonClass.ofChains L c l) =
      (Cᵣ T).pOpcycles 2 (((T).singularChainComplexπ Zₘ).f 2 z) := by
  rw [PolygonClass.ofChains, ← ModuleCat.comp_apply, p_opcyclesMap,
    ModuleCat.comp_apply]
  exact labelledThomChainMap_of_totalSpaceLift C L sec hsec hnonzero c l z hproj hbdry

end JainFirst

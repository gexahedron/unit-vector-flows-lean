module

public import JainFirst.DeterminantSquareDisk
public import JainFirst.RelativeEvaluationCore
import all JainFirst.RelativeEvaluationCore
import all JainFirst.DeterminantSquareDisk
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# The labelled chain map to the Thom pair

For each boundary label, fibrewise scalar multiplication joins the zero
section to the chosen nonzero section. On relative chains of the Thom pair,
the endpoint section vanishes. These actual homotopies therefore supply the
null-homotopies defining a map from the labelled mapping cone to the Thom
relative complex. No equality of evaluations is imposed as a hypothesis.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory CategoryTheory.Limits
  HomologicalComplex HomologicalComplex.homotopyCofiber Set TauCeti

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Ch" => ChainComplex (ModuleCat ℤ) ℕ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ

variable {X : TopCat.{0}} {ι : Type} (L : ι → Set X)

def labelSingularInclusion (j : ι) : (Cₛ (TopCat.of (L j))) ⟶ Cₛ X :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (L j)))) Zₘ

def labelledChainComponent {M : ModuleCat.{0} ℤ} (n : ℕ)
    (a : ∀ j, (Cₛ (TopCat.of (L j))).X n ⟶ M) : (labelledChains X L).X n ⟶ M :=
  inv (sigmaComparison (eval _ _ n) (fun j ↦ Cₛ (TopCat.of (L j)))) ≫ Sigma.desc a

theorem side_labelledChainComponent {M : ModuleCat.{0} ℤ} (n : ℕ)
    (a : ∀ j, (Cₛ (TopCat.of (L j))).X n ⟶ M) (j : ι) :
    PolygonClass.side L j n ≫ labelledChainComponent L n a = a j := by
  let K (j : ι) := Cₛ (TopCat.of (L j))
  change (eval _ _ n).map (Sigma.ι K j) ≫
    inv (sigmaComparison (eval _ _ n) K) ≫ Sigma.desc a = a j
  rw [map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_comp_desc]

theorem labelledChain_side_ext {M : ModuleCat.{0} ℤ} (n : ℕ)
    {f g : (labelledChains X L).X n ⟶ M}
    (h : ∀ j, PolygonClass.side L j n ≫ f = PolygonClass.side L j n ≫ g) : f = g := by
  rw [← cancel_epi (sigmaComparison (eval _ _ n) (fun j ↦ Cₛ (TopCat.of (L j))))]
  apply Sigma.hom_ext
  intro j
  simp only [ι_comp_sigmaComparison_assoc]
  exact h j

@[reassoc]
theorem side_labelSingularInclusion (j : ι) (n : ℕ) :
    PolygonClass.side L j n ≫ (labelledInclusion X L).f n =
      (labelSingularInclusion L j).f n := by
  rw [PolygonClass.side, ← comp_f, labelledInclusion, Sigma.ι_comp_desc]
  rfl

def labelledNullHomotopy {K : Ch} (α : (Cₛ X) ⟶ K)
    (h : ∀ j, Homotopy (labelSingularInclusion L j ≫ α) 0) :
    Homotopy (labelledInclusion X L ≫ α) 0 where
  hom a b := labelledChainComponent L a fun j ↦ (h j).hom a b
  zero a b hab := by
    apply labelledChain_side_ext L a
    intro j
    rw [side_labelledChainComponent, (h j).zero a b hab, comp_zero]
  comm a := by
    apply labelledChain_side_ext L a
    intro j
    simp only [comp_f, side_labelSingularInclusion_assoc,
      dNext, prevD, AddMonoidHom.mk'_apply, Preadditive.comp_add, zero_f,
      add_zero]
    change (labelSingularInclusion L j).f a ≫ α.f a =
      (Sigma.ι (fun j ↦ Cₛ (TopCat.of (L j))) j).f a ≫
        (labelledChains X L).d a ((ComplexShape.down ℕ).next a) ≫ _ + _
    rw [Hom.comm_assoc]
    change (labelSingularInclusion L j).f a ≫ α.f a =
      (Cₛ (TopCat.of (L j))).d a ((ComplexShape.down ℕ).next a) ≫
        (PolygonClass.side L j ((ComplexShape.down ℕ).next a) ≫
          labelledChainComponent L ((ComplexShape.down ℕ).next a)
            (fun j ↦ (h j).hom ((ComplexShape.down ℕ).next a) a)) +
      PolygonClass.side L j a ≫
        labelledChainComponent L a (fun j ↦ (h j).hom a ((ComplexShape.down ℕ).prev a)) ≫
          K.d ((ComplexShape.down ℕ).prev a) a
    rw [side_labelledChainComponent, ← Category.assoc, side_labelledChainComponent]
    simpa only [comp_f, zero_f, add_zero, dNext, prevD, AddMonoidHom.mk'_apply] using (h j).comm a

variable {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)
  (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

local instance labelledThomChain_realModule : ∀ x, Module ℝ (C.Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
local instance labelledThomChain_scalarTower : ∀ x, IsScalarTower ℝ ℂ (C.Fiber x) := fun _ ↦
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
local instance labelledThomChain_realVectorBundle : VectorBundle ℝ ℂ C.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ C.Fiber

local notation "T" => thomPair ℂ C.Fiber
set_option quotPrecheck false in
local notation "S" => (singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj Zₘ

/-- The zero section followed by passage to the relative Thom complex. -/
def zeroSectionRelativeChainMap : (Cₛ X) ⟶ Cᵣ T :=
  (S).map (zeroSectionHom ℂ C.Fiber) ≫ (T).singularChainComplexπ Zₘ

/-- The actual scalar homotopy on a label, after passage to Thom relative
chains, contracts the restricted zero-section map to zero. -/
def sectionLabelNullHomotopy (j : ι) :
    Homotopy (labelSingularInclusion L j ≫ zeroSectionRelativeChainMap C) 0 := by
  let P := TopPair.ofSubset (L j)
  let s := determinantSquareSectionPairMap (P := P) (C := C)
    (sec j) (hsec j) (hnonzero j)
  let H := ((zeroSectionHomotopy (hsec j)).singularChainComplexFunctorObjMap Zₘ).compLeft
    (labelSingularInclusion L j)
  let H' := H.compRight ((T).singularChainComplexπ Zₘ)
  have hend : (labelSingularInclusion L j ≫ (S).map (TopPair.Hom.fst s)) ≫
      (T).singularChainComplexπ Zₘ = 0 := by
    change ((S).map P.map ≫ (S).map (TopPair.Hom.fst s)) ≫ _ = _
    rw [← (S).map_comp, ← TopPair.Hom.w s, (S).map_comp, Category.assoc]
    have hz : (S).map (T).map ≫ (T).singularChainComplexπ Zₘ = 0 :=
      ((T).singularChainComplexShortComplex Zₘ).zero
    rw [hz, comp_zero]
  have hf : (S).map (TopPair.Hom.fst s) =
      (S).map (TopCat.ofHom ⟨fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace), hsec j⟩) := rfl
  rw [hf] at hend
  exact (Homotopy.ofEq (Category.assoc _ _ _).symm).trans
    (H'.trans (Homotopy.ofEq hend))

/-- The canonical map from labelled chains to Thom relative chains, built
from the zero section and the actual zero-to-boundary-section homotopies. -/
def labelledThomChainMap : polygonComplex X L ⟶ Cᵣ T :=
  homotopyCofiber.desc (labelledInclusion X L) (zeroSectionRelativeChainMap C)
    (labelledNullHomotopy L (zeroSectionRelativeChainMap C)
      (sectionLabelNullHomotopy L C sec hsec hnonzero))

/-- On ambient chains the canonical map is the zero-section map. -/
theorem inrX_labelledThomChainMap (n : ℕ) :
    inrX (labelledInclusion X L) n ≫ (labelledThomChainMap L C sec hsec hnonzero).f n =
      (zeroSectionRelativeChainMap C).f n :=
  inrX_desc_f _ _ _ n

/-- The boundary part of the canonical map is the sum of the actual section
homotopy prisms. -/
theorem side_inlX_labelledThomChainMap (j : ι) (n : ℕ) :
    PolygonClass.side L j n ≫ inlX (labelledInclusion X L) n (n + 1) rfl ≫
      (labelledThomChainMap L C sec hsec hnonzero).f (n + 1) =
        (sectionLabelNullHomotopy L C sec hsec hnonzero j).hom n (n + 1) := by
  rw [labelledThomChainMap, inlX_desc_f]
  exact side_labelledChainComponent L n _ j

/-- A literal labelled two-chain is sent to its zero-section image minus the
section homotopy prisms on its labelled boundary. -/
theorem labelledThomChainMap_twoChain
    (c : (Cₛ X).X 2) (l : (labelledChains X L).X 1) :
    (labelledThomChainMap L C sec hsec hnonzero).f 2
      (inrX (labelledInclusion X L) 2 c - inlX (labelledInclusion X L) 1 2 (by simp) l) =
      (zeroSectionRelativeChainMap C).f 2 c -
        (labelledNullHomotopy L (zeroSectionRelativeChainMap C)
          (sectionLabelNullHomotopy L C sec hsec hnonzero)).hom 1 2 l := by
  rw [map_sub]
  have hc := congrArg (fun g : (Cₛ X).X 2 ⟶ (Cᵣ T).X 2 ↦ g c)
    (inrX_labelledThomChainMap L C sec hsec hnonzero 2)
  have hl := congrArg (fun g : (labelledChains X L).X 1 ⟶ (Cᵣ T).X 2 ↦ g l)
    (inlX_desc_f (labelledInclusion X L) (zeroSectionRelativeChainMap C)
      (labelledNullHomotopy L (zeroSectionRelativeChainMap C)
        (sectionLabelNullHomotopy L C sec hsec hnonzero)) 1 2 (by simp))
  exact congrArg₂ (· - ·) hc hl

end JainFirst

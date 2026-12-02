module

public import JainFirst.ClosedLabelledThomWinding
import all JainFirst.LabelledThomChainMap
import all JainFirst.RelativeEvaluationCore
import all JainFirst.RelativeLineWinding

/-!
# Restriction of the labelled Thom map to one boundary label

The scalar homotopy defining the labelled Thom map extends over the ambient
space when only one boundary section is used. It therefore identifies the
restriction of the labelled map with the ordinary relative section map.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits HomologicalComplex
  HomologicalComplex.homotopyCofiber TauCeti

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Ch" => ChainComplex (ModuleCat ℤ) ℕ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ

/-- Extending a homotopy across the ambient complex gives a homotopy between
the corresponding maps out of its mapping cone. -/
def coneDescHomotopy {F G K : Ch} (i : F ⟶ G) {α β : G ⟶ K}
    (H : Homotopy α β) (hβ : Homotopy (i ≫ β) 0) :
    Homotopy (desc i α ((H.compLeft i).trans hβ)) (desc i β hβ) where
  hom a b := sndX i a ≫ H.hom a b
  zero a b hab := by rw [H.zero a b hab, comp_zero]
  comm n := by
    have h := H.comm n
    simp only [dNext, prevD, AddMonoidHom.mk'_apply] at h ⊢
    by_cases hn : (ComplexShape.down ℕ).Rel n ((ComplexShape.down ℕ).next n)
    · rw [desc_f _ _ _ _ _ hn, desc_f _ _ _ _ _ hn]
      simp only [Homotopy.trans_hom, Homotopy.compLeft_hom,
        homotopyCofiber_d, d_sndX_assoc _ _ _ hn,
        Preadditive.comp_add, Preadditive.add_comp, Category.assoc, h]
      abel
    · rw [desc_f' _ _ _ _ hn, desc_f' _ _ _ _ hn]
      rw [G.shape _ _ hn, zero_comp, zero_add] at h
      rw [(homotopyCofiber i).shape _ _ hn]
      simp only [zero_comp, zero_add, Category.assoc, h, Preadditive.comp_add]

variable {X : TopCat.{0}} {ι : Type} (L : ι → Set X)

/-- The usual quasi-isomorphism from a single-label cone to relative chains. -/
def labelRelativeComparison (j : ι) :
    homotopyCofiber (labelSingularInclusion L j) ⟶ Cᵣ (TopPair.ofSubset (L j)) :=
  desc (labelSingularInclusion L j) ((TopPair.ofSubset (L j)).singularChainComplexπ Zₘ)
    (Homotopy.ofEq ((TopPair.ofSubset (L j)).singularChainComplexShortComplex Zₘ).zero)

instance labelRelativeComparison_quasiIso (j : ι) : QuasiIso (labelRelativeComparison L j) :=
  ShortComplex.ShortExact.quasiIso_homotopyCofiberDesc
    ((TopPair.ofSubset (L j)).shortExact_singularChainComplexShortComplex Zₘ)
    (fun n ↦ ⟨n + 1, rfl⟩)

/-- The inclusion of the cone of one boundary label into the labelled cone. -/
def labelConeInclusion (j : ι) :
    homotopyCofiber (labelSingularInclusion L j) ⟶ polygonComplex X L :=
  mapArrowHom _ _ (fun n ↦ ⟨n + 1, rfl⟩)
    (Arrow.homMk' (Sigma.ι (fun j ↦ Cₛ (TopCat.of (L j))) j) (𝟙 _)
      (by simp only [labelledInclusion, Sigma.ι_comp_desc, Category.comp_id]; rfl))

/-- The homology lift of an ordinary relative class is its literal image in
the labelled cone. -/
theorem closedLabelledHomologyLift_disc (j : ι)
    (B : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)) :
    closedLabelledHomologyLift L
        ⟨PolygonClass.disc L j B, PolygonClass.boundary_disc L j B⟩ =
      homologyMap (labelConeInclusion L j) 2
        ((inv (homologyMap (labelRelativeComparison L j) 2)) B) := by
  apply (ModuleCat.mono_iff_injective ((polygonComplex X L).homologyι 2)).mp inferInstance
  rw [closedLabelledHomologyLift_class]
  rfl

variable {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)
  (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

local instance labelledThomRestriction_realModule : ∀ x, Module ℝ (C.Fiber x) := fun _ ↦ inferInstanceAs (Module ℝ ℂ)
local instance labelledThomRestriction_scalarTower : ∀ x, IsScalarTower ℝ ℂ (C.Fiber x) := fun _ ↦
  inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
local instance labelledThomRestriction_realVectorBundle : VectorBundle ℝ ℂ C.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ C.Fiber

/-- Restriction to one label retains exactly that section's scalar homotopy. -/
theorem labelConeInclusion_comp_labelledThomChainMap (j : ι) :
    labelConeInclusion L j ≫ labelledThomChainMap L C sec hsec hnonzero =
      desc (labelSingularInclusion L j) (zeroSectionRelativeChainMap C)
        (sectionLabelNullHomotopy L C sec hsec hnonzero j) := by
  ext n : 1
  cases n with
  | zero =>
    apply ext_from_X' (labelSingularInclusion L j) 0 (by simp)
    simp only [comp_f, labelConeInclusion, inrX_mapArrowHom_f_assoc,
      Arrow.homMk'_right, id_f, Category.id_comp, inrX_labelledThomChainMap, inrX_desc_f]
  | succ n =>
    apply ext_from_X (labelSingularInclusion L j) n (n + 1) rfl
    · simp only [comp_f, labelConeInclusion, inlX_mapArrowHom_f_assoc,
        Arrow.homMk'_left, inlX_desc_f]
      exact side_inlX_labelledThomChainMap L C sec hsec hnonzero j n
    · simp only [comp_f, labelConeInclusion, inrX_mapArrowHom_f_assoc,
        Arrow.homMk'_right, id_f, Category.id_comp, inrX_labelledThomChainMap, inrX_desc_f]

/-- The restriction to one label is homotopic to its actual relative section
map. The homotopy is induced by scalar multiplication in the bundle. -/
def labelConeSectionHomotopy (j : ι) :
    Homotopy (labelConeInclusion L j ≫ labelledThomChainMap L C sec hsec hnonzero)
      (labelRelativeComparison L j ≫
        TopPair.singularChainComplexMap
          (determinantSquareSectionPairMap (P := TopPair.ofSubset (L j)) (C := C)
            (sec j) (hsec j) (hnonzero j)) Zₘ) := by
  let P := TopPair.ofSubset (L j)
  let T := thomPair ℂ C.Fiber
  let s := determinantSquareSectionPairMap (P := P) (C := C)
    (sec j) (hsec j) (hnonzero j)
  let β := P.singularChainComplexπ Zₘ ≫ TopPair.singularChainComplexMap s Zₘ
  have hβ : labelSingularInclusion L j ≫ β = 0 := by
    rw [← Category.assoc]
    change (P.singularChainComplexShortComplex Zₘ).f ≫
      (P.singularChainComplexShortComplex Zₘ).g ≫ _ = 0
    rw [(P.singularChainComplexShortComplex Zₘ).zero_assoc, zero_comp]
  let H : Homotopy (zeroSectionRelativeChainMap C) β :=
    (((zeroSectionHomotopy (hsec j)).singularChainComplexFunctorObjMap Zₘ).compRight
      (T.singularChainComplexπ Zₘ)).trans
      (Homotopy.ofEq (TopPair.singularChainComplexπ_pair_naturality s Zₘ))
  have hN : sectionLabelNullHomotopy L C sec hsec hnonzero j =
      (H.compLeft (labelSingularInclusion L j)).trans (Homotopy.ofEq hβ) := by
    ext : 1
    funext a b
    simp only [sectionLabelNullHomotopy, H, Homotopy.trans_hom,
      Homotopy.ofEq_hom, Homotopy.compLeft_hom, Homotopy.compRight_hom,
      Pi.zero_apply, zero_add, add_zero, Category.assoc]
    rfl
  have he : desc (labelSingularInclusion L j) β (Homotopy.ofEq hβ) =
      labelRelativeComparison L j ≫ TopPair.singularChainComplexMap s Zₘ := by
    ext n : 1
    simp only [labelRelativeComparison, comp_f, desc_ofEq_f, β, Category.assoc]
    rfl
  exact (Homotopy.ofEq (labelConeInclusion_comp_labelledThomChainMap
      L C sec hsec hnonzero j)).trans
    ((Homotopy.ofEq (congrArg (desc (labelSingularInclusion L j)
        (zeroSectionRelativeChainMap C)) hN)).trans
      ((coneDescHomotopy (labelSingularInclusion L j) H (Homotopy.ofEq hβ)).trans
        (Homotopy.ofEq he)))

/-- On every ordinary relative class, canonical labelled Thom winding is the
winding of the actual boundary section. -/
theorem closedLabelledThomWinding_disc (j : ι)
    (B : ↥((TopPair.ofSubset (L j)).singularHomology Zₘ 2)) :
    closedLabelledThomWinding L C sec hsec hnonzero
        ⟨PolygonClass.disc L j B, PolygonClass.boundary_disc L j B⟩ =
      complexLineSectionWinding
        (determinantSquareSectionPairMap (P := TopPair.ofSubset (L j)) (C := C)
          (sec j) (hsec j) (hnonzero j)) B := by
  let s := determinantSquareSectionPairMap (P := TopPair.ofSubset (L j)) (C := C)
    (sec j) (hsec j) (hnonzero j)
  have h := (labelConeSectionHomotopy L C sec hsec hnonzero j).homologyMap_eq 2
  rw [homologyMap_comp, homologyMap_comp] at h
  have h' := congrArg
    (fun f : (homotopyCofiber (labelSingularInclusion L j)).homology 2 ⟶
        (thomPair ℂ C.Fiber).singularHomology Zₘ 2 ↦
      inv (homologyMap (labelRelativeComparison L j) 2) ≫ f) h
  simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp] at h'
  rw [closedLabelledThomWinding_eq, closedLabelledHomologyLift_disc]
  rw [complexLineSectionWinding, ModuleCat.comp_apply]
  have he := ConcreteCategory.congr_hom h' B
  simpa only [ModuleCat.comp_apply] using
    congrArg (fun z ↦ complexLineThomWinding (E := C.Fiber) z) he

end JainFirst

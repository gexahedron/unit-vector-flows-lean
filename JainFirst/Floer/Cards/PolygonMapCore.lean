module

public import JainFirst.RelativeEvaluationCore
import all JainFirst.RelativeEvaluationCore

/-!
# Pushforward of labelled polygon classes

A continuous map carrying each source label into its prescribed target label induces a map
on polygon classes. The label function need not be injective. The construction uses the actual
mapping cones, so it also applies to classes with nonzero end boundary.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace JainFirst.PolygonClass

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

variable {ι κ : Type} {X Y : TopCat.{0}}

/-- Restrict a continuous map to one of its prescribed boundary labels. -/
@[expose]
def labelRestriction (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) (i : ι) :
    TopCat.of (L i) ⟶ TopCat.of (A (label i)) :=
  TopCat.ofHom ⟨fun z ↦ ⟨f z, hf i z.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Push each labelled chain into its prescribed target summand. -/
def labelledMap (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) :
    labelledChains X L ⟶ labelledChains Y A :=
  Sigma.desc fun i ↦ 𝔐 (labelRestriction L A f label hf i) ≫
    Sigma.ι (fun j ↦ Cₛ (TopCat.of (A j))) (label i)

private theorem labelledMap_comm (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) :
    labelledMap L A f label hf ≫ labelledInclusion Y A = labelledInclusion X L ≫ 𝔐 f := by
  apply Sigma.hom_ext
  intro i
  simp only [labelledMap, labelledInclusion, Sigma.ι_comp_desc_assoc, Category.assoc,
    Sigma.ι_comp_desc]
  change 𝔐 (labelRestriction L A f label hf i) ≫
    𝔐 (TopCat.ofHom (ContinuousMap.subtypeVal (A (label i)))) =
      𝔐 (TopCat.ofHom (ContinuousMap.subtypeVal (L i))) ≫ 𝔐 f
  simp only [SSet.chainComplexMap, ← Functor.map_comp]
  rfl

private def mapComplex (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) :
    polygonComplex X L ⟶ polygonComplex Y A :=
  mapArrowHom (labelledInclusion X L) (labelledInclusion Y A) (fun j ↦ ⟨j + 1, rfl⟩)
    (Arrow.homMk' (labelledMap L A f label hf) (𝔐 f) (labelledMap_comm L A f label hf))

/-- Push a polygon class forward by a continuous map and a function on its boundary labels. -/
def map (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) :
    PolygonClass X L ⟶ PolygonClass Y A :=
  opcyclesMap (mapComplex L A f label hf) 2

set_option backward.isDefEq.respectTransparency false in
/-- Pushforward acts on the ambient chain and on each labelled side chain separately. -/
theorem map_ofChains (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i)))
    (c : (Cₛ X).X 2) (l : (labelledChains X L).X 1) :
    map L A f label hf (ofChains L c l) =
      ofChains A ((𝔐 f).f 2 c) ((labelledMap L A f label hf).f 1 l) := by
  unfold map ofChains
  rw [← ModuleCat.comp_apply, p_opcyclesMap, ModuleCat.comp_apply, map_sub]
  apply congrArg ((polygonComplex Y A).pOpcycles 2)
  apply congrArg₂ (· - ·)
  · have h : inrX (labelledInclusion X L) 2 ≫ (mapComplex L A f label hf).f 2 =
        (𝔐 f).f 2 ≫ inrX (labelledInclusion Y A) 2 :=
      inrX_mapArrowHom_f _ _ _ _ 2
    exact ConcreteCategory.congr_hom h c
  · have h : inlX (labelledInclusion X L) 1 2 rfl ≫ (mapComplex L A f label hf).f 2 =
        (labelledMap L A f label hf).f 1 ≫ inlX (labelledInclusion Y A) 1 2 rfl :=
      inlX_mapArrowHom_f _ _ _ _ 1 2 rfl
    exact ConcreteCategory.congr_hom h l

/-- On a side with label `i`, pushforward restricts the continuous map to that label and
then inserts the result in its prescribed target summand. -/
theorem labelledMap_side (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i)))
    (i : ι) (n : ℕ) (l : (Cₛ (TopCat.of (L i))).X n) :
    (labelledMap L A f label hf).f n (side L i n l) =
      side A (label i) n ((𝔐 (labelRestriction L A f label hf i)).f n l) := by
  have h : side L i n ≫ (labelledMap L A f label hf).f n =
      (𝔐 (labelRestriction L A f label hf i)).f n ≫ side A (label i) n := by
    rw [side, ← comp_f, labelledMap, Sigma.ι_comp_desc]
    rfl
  exact ConcreteCategory.congr_hom h l

end JainFirst.PolygonClass

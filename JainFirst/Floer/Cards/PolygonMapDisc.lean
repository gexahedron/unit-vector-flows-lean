module

public import JainFirst.Floer.Cards.PolygonMapCore
import all JainFirst.Floer.Cards.PolygonMapCore
import all JainFirst.RelativeEvaluationCore

/-! Naturality of ordinary relative disc classes inside the labelled polygon complex. -/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace JainFirst.PolygonClass

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

variable {ι κ : Type} {X Y : TopCat.{0}}

set_option backward.isDefEq.respectTransparency false

/-- The ordinary map of pairs belonging to one boundary label. -/
@[expose]
def labelPairMap (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) (i : ι) :
    TopPair.ofSubset (L i) ⟶ TopPair.ofSubset (A (label i)) :=
  TopPair.ofSubsetMap f (hf i)

private def discMapComplex (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) (i : ι) :
    homotopyCofiber (pairInclusion X L i) ⟶ homotopyCofiber (pairInclusion Y A (label i)) :=
  mapArrowHom _ _ hasPrev
    (Arrow.homMk' (𝔐 (labelRestriction L A f label hf i)) (𝔐 f) (by
      simp only [pairInclusion, SSet.chainComplexMap, ← Functor.map_comp]
      rfl))

private theorem discMapComplex_comparison (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) (i : ι) :
    discMapComplex L A f label hf i ≫ discComparison A (label i) =
      discComparison L i ≫ TopPair.singularChainComplexMap (labelPairMap L A f label hf i) Zₘ := by
  ext n : 1
  simp only [comp_f,discComparison_f,Category.assoc]
  dsimp only [discMapComplex]
  rw [← Category.assoc, mapArrowHom_f_sndX]
  rw [Category.assoc]
  congr 1
  simpa only [comp_f,labelPairMap,TopPair.ofSubsetMap_fst,pairQuotient,
    Arrow.homMk'_right] using
    congrArg (fun g ↦ g.f n) (TopPair.singularChainComplexπ_pair_naturality
      (labelPairMap L A f label hf i) Zₘ)

private theorem discMapComplex_inclusion (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) (i : ι) :
    discInclusion L i ≫ mapComplex L A f label hf =
      discMapComplex L A f label hf i ≫ discInclusion A (label i) := by
  dsimp only [discInclusion,mapComplex,discMapComplex]
  rw [← mapArrowHom_comp,← mapArrowHom_comp]
  congr 1
  apply Arrow.hom_ext
  · simp [discArrow,labelledMap]
  · simp [discArrow]

/-- Pushing forward a single-label disc agrees with ordinary relative homology pushforward. -/
theorem map_disc (L : ι → Set X) (A : κ → Set Y) (f : X ⟶ Y)
    (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (A (label i))) (i : ι) :
    disc L i ≫ map L A f label hf =
      TopPair.singularHomologyMap (labelPairMap L A f label hf i) Zₘ 2 ≫
        disc A (label i) := by
  apply (cancel_epi (homologyMap (discComparison L i) 2)).1
  simp only [disc,Category.assoc,IsIso.hom_inv_id_assoc]
  change homologyMap (discInclusion L i) 2 ≫
      (polygonComplex X L).homologyι 2 ≫ opcyclesMap (mapComplex L A f label hf) 2 = _
  rw [← homologyι_naturality]
  rw [← Category.assoc,← homologyMap_comp,discMapComplex_inclusion,homologyMap_comp,
    Category.assoc]
  have h := congrArg (fun g ↦ homologyMap g 2)
    (discMapComplex_comparison L A f label hf i)
  simp only [homologyMap_comp] at h
  change _ = homologyMap (discComparison L i) 2 ≫
    homologyMap (TopPair.singularChainComplexMap (labelPairMap L A f label hf i) Zₘ) 2 ≫ _
  rw [← reassoc_of% h,IsIso.hom_inv_id_assoc]

end JainFirst.PolygonClass

module

public import JainFirst.BackgroundBraneCore
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-! Relative coefficient classes on an actual image subspace. An ambient
homeomorphism homotopic to the identity preserves the background, so the
inverse image-pair map transports a brane without changing that background. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.CoefficientTransport

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {X : Type} [TopologicalSpace X] (L : Set X) (h : X ≃ₜ X)

/-- The actual pair whose boundary is the image of the original boundary. -/
abbrev imagePair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of X) (h '' L)

/-- The homeomorphism restricts to an isomorphism of the two actual pairs. -/
def imagePairIso : TopPair.ofSubset (X := TopCat.of X) L ≅ imagePair L h :=
  TopPair.ofSubsetIso h (fun x ↦ by simp only [Set.mem_image, h.injective.eq_iff]; simp)

@[simp] theorem imagePairIso_hom_fst :
    TopPair.Hom.fst (imagePairIso L h).hom = TopCat.ofHom (h : C(X, X)) := by
  dsimp only [imagePairIso]
  erw [TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst]

@[simp] theorem imagePairIso_inv_fst :
    TopPair.Hom.fst (imagePairIso L h).inv = TopCat.ofHom (h.symm : C(X, X)) := by
  dsimp only [imagePairIso]
  erw [TopPair.ofSubsetIso_inv, TopPair.ofSubsetMap_fst]

/-- A homotopy from the identity to the homeomorphism also supplies one from
its inverse to the identity; no inverse family of maps is required. -/
theorem inverse_homotopic_id
    (H : ContinuousMap.Homotopic (ContinuousMap.id X) (h : C(X, X))) :
    ContinuousMap.Homotopic (h.symm : C(X, X)) (ContinuousMap.id X) := by
  have t := (ContinuousMap.Homotopic.refl (h.symm : C(X, X))).comp H
  convert t using 1
  · ext x
    rfl
  · ext x
    exact (h.symm_apply_apply x).symm

/-- The background is unchanged under pullback by the inverse endpoint map. -/
theorem inverse_preserves_background (M : ModuleCat.{0} ℤ)
    (H : ContinuousMap.Homotopic (ContinuousMap.id X) (h : C(X, X)))
    (χ : CohomologyTwo M (TopCat.of X)) :
    TopCat.singularCohomologyMap (TopCat.ofHom (h.symm : C(X, X))) 2 χ = χ := by
  obtain ⟨H'⟩ := inverse_homotopic_id h H
  have hmap := TopCat.Homotopy.congr_singularCohomologyMap
    (X := TopCat.of X) (Y := TopCat.of X) H' Zₘ ℤ M 2
  change TopCat.singularCohomologyMap (TopCat.ofHom (h.symm : C(X, X))) 2 =
    TopCat.singularCohomologyMap (𝟙 (TopCat.of X)) 2 at hmap
  rw [TopCat.singularCohomologyMap_id] at hmap
  exact ConcreteCategory.congr_hom hmap χ

variable {M : ModuleCat.{0} ℤ} {χ : CohomologyTwo M (TopCat.of X)}

/-- The relative lift on the literal image boundary, over the same ambient background. -/
def imageBrane (H : ContinuousMap.Homotopic (ContinuousMap.id X) (h : C(X, X)))
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of X) L) M χ) :
    BackgroundBrane (imagePair L h) M χ :=
  ⟨(β.pullback (imagePairIso L h).inv).val, by
    have hb := (β.pullback (imagePairIso L h).inv).property
    exact hb.trans (by
      rw [imagePairIso_inv_fst]
      exact inverse_preserves_background h M H χ)⟩

/-- Evaluation on the image boundary is evaluation after the actual inverse pair map. -/
theorem imageBrane_evaluate
    (H : ContinuousMap.Homotopic (ContinuousMap.id X) (h : C(X, X)))
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of X) L) M χ)
    (B : ↥((imagePair L h).singularHomology Zₘ 2)) :
    (imageBrane L h H β).evaluate B =
      β.evaluate (TopPair.singularHomologyMap (imagePairIso L h).inv Zₘ 2 B) := by
  change (β.pullback (imagePairIso L h).inv).evaluate B = _
  exact BackgroundBrane.evaluate_pullback β (imagePairIso L h).inv B

end JainFirst.CoefficientTransport

module

public import JainFirst.Pairwise.IntegralCoefficientAssembly

/-! Transfer relative degree characters from an incoming boundary by the actual
long exact sequences of pairs. This is the homological step needed to extend
the even Maslov character from the incoming torus to the surgery cobordism. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti

namespace JainFirst.Pairwise.IntegralCoefficients

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The actual map of relative second homology is onto if its ambient H₂ map
and boundary H₁ map are onto and the source ambient H₁ vanishes. -/
theorem relativeTwo_surjective {P Q : TopPair.{0}} (f : P ⟶ Q)
    (hX : IsZero ((TopCat.toSSet.obj P.fst).homology Zₘ 1))
    (h₂ : Function.Surjective (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) Zₘ 2))
    (h₁ : Function.Surjective (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) Zₘ 1)) :
    Function.Surjective (TopPair.singularHomologyMap f Zₘ 2) := by
  have hδepi : Epi (P.singularHomologyδ Zₘ 2 1) :=
    (P.singularHomology_exact_subspace Zₘ 2 1).epi_f (hX.eq_of_tgt _ 0)
  have hδ : Function.Surjective (P.singularHomologyδ Zₘ 2 1) :=
    (ModuleCat.epi_iff_surjective _).1 hδepi
  intro z
  obtain ⟨c,hc⟩ := h₁ ((Q.singularHomologyδ Zₘ 2 1) z)
  obtain ⟨b,hb⟩ := hδ c
  have hn : SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) Zₘ 1
      ((P.singularHomologyδ Zₘ 2 1) b) =
        (Q.singularHomologyδ Zₘ 2 1) (TopPair.singularHomologyMap f Zₘ 2 b) :=
    ConcreteCategory.congr_hom (TopPair.singularHomologyδ_naturality (R := Zₘ) f 2 1) b
  have hz : (Q.singularHomologyδ Zₘ 2 1) (z - TopPair.singularHomologyMap f Zₘ 2 b) = 0 := by
    rw [map_sub, ← hn, hb, hc, sub_self]
  let C := ShortComplex.mk _ _ (Q.singularHomologyπ_comp_singularHomologyδ Zₘ 2 1)
  obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff C).mp
    (Q.singularHomology_exact_relative Zₘ 2 1) _ hz
  obtain ⟨a',ha'⟩ := h₂ a
  refine ⟨b + P.singularHomologyπ Zₘ 2 a', ?_⟩
  have hn' : Q.singularHomologyπ Zₘ 2
      (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) Zₘ 2 a') =
        TopPair.singularHomologyMap f Zₘ 2 (P.singularHomologyπ Zₘ 2 a') :=
    ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality f Zₘ 2) a'
  erw [map_add, ← hn', ha', ha]
  abel

/-- For nested actual boundary subsets in one ambient space, only the H₁
surjectivity of the boundary inclusion is an additional hypothesis. -/
theorem relativeTwo_inclusion_surjective (X : TopCat.{0}) {A B : Set X} (h : A ⊆ B)
    (hX : IsZero ((TopCat.toSSet.obj X).homology Zₘ 1))
    (h₁ : Function.Surjective (SSet.homologyMap
      (TopCat.toSSet.map (TopPair.Hom.snd (TopPair.ofSubsetMap (𝟙 X) h))) Zₘ 1)) :
    Function.Surjective (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) h) Zₘ 2) := by
  refine relativeTwo_surjective (P := TopPair.ofSubset (X := X) A)
    (Q := TopPair.ofSubset (X := X) B) (TopPair.ofSubsetMap (𝟙 X) h) hX ?_ h₁
  have hf : TopPair.Hom.fst (TopPair.ofSubsetMap (𝟙 X) h) = 𝟙 X := by
    erw [TopPair.ofSubsetMap_fst]
  erw [hf, TopCat.toSSet.map_id, SSet.homologyMap_id]
  exact Function.surjective_id

/-- Divisibility of an integral relative character transfers along a surjective
relative-homology map; no division theorem in a new coefficient field is needed. -/
theorem character_dvd_of_surjective {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) (μ : B →+ ℤ) (k : ℤ)
    (h : ∀ a, k ∣ μ (f a)) : ∀ b, k ∣ μ b := by
  intro b
  obtain ⟨a,rfl⟩ := hf b
  exact h a

end JainFirst.Pairwise.IntegralCoefficients

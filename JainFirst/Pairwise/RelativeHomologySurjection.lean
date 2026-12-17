module

public import JainFirst.Pairwise.OpenCoverHomology

/-! # Surjectivity on relative homology without ambient vanishing

The epimorphism half of the five lemma shows that surjectivity on
boundary Hₙ gives surjectivity on relative Hₙ₊₁ when the ambient map
is an isomorphism. No vanishing assumption on ambient Hₙ is needed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits

namespace JainFirst.Pairwise.RelativeHomologySurjection

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The epimorphism form of the five lemma for actual relative singular homology. -/
theorem epi_relativeHomologyMap {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (h₂ : Epi (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) Zₘ n))
    (h₁ : ∀ m, m + 1 = n →
      Epi (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) Zₘ m))
    (h₀ : ∀ m, m + 1 = n →
      Mono (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) Zₘ m)) :
    Epi (TopPair.singularHomologyMap f Zₘ n) := by
  have H := HomologicalComplex.HomologySequence.epi_homologyMap_τ₃
    (SSetPair.chainComplexShortComplexMap (TopPair.toSSetPair.map f) Zₘ)
    ((TopPair.toSSetPair.obj P).shortExact_chainComplexShortComplex Zₘ)
    ((TopPair.toSSetPair.obj Q).shortExact_chainComplexShortComplex Zₘ) n
  simp only [SSetPair.chainComplexShortComplexMap_τ₁,
    SSetPair.chainComplexShortComplexMap_τ₂,
    SSetPair.chainComplexShortComplexMap_τ₃, ComplexShape.down_Rel] at H
  exact H h₂ h₁ h₀

/-- With the ambient space unchanged up to isomorphism, surjectivity on boundary
Hₙ implies surjectivity on relative Hₙ₊₁, regardless of ambient homology. -/
theorem relativeSucc_surjective_of_ambientIso {P Q : TopPair.{0}} (f : P ⟶ Q)
    [IsIso (TopPair.Hom.fst f)] (n : ℕ)
    (h₁ : Function.Surjective
      (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) Zₘ n)) :
    Function.Surjective (TopPair.singularHomologyMap f Zₘ (n + 1)) := by
  have hA : Epi (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) Zₘ n) :=
    (ModuleCat.epi_iff_surjective _).2 h₁
  have hF (m : ℕ) : IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopPair.Hom.fst f)) Zₘ m) := by
    change IsIso (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) m).obj Zₘ).map
      (TopPair.Hom.fst f))
    infer_instance
  have he := epi_relativeHomologyMap f (n + 1)
    (by have := hF (n + 1); infer_instance)
    (by
      intro m hm
      have hmn : m = n := by omega
      subst m
      exact hA)
    (by intro m _; have := hF m; infer_instance)
  exact (ModuleCat.epi_iff_surjective _).1 he

end JainFirst.Pairwise.RelativeHomologySurjection

module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Prod
public import JainFirst.Floer.V5.Cards.Morse2Transversality
import TauCeti.Geometry.Manifold.MFDeriv.Prod

/-!
# Products and unique index-zero critical points

The separated sum has a unique index-zero critical point if each factor does. Together
with the existing product theorem for adapted Morse--Smale fields, this gives the binary
product construction, including strict global minimality. The index-zero condition is
stated separately from global minimality: the latter alone would not suffice.
-/

public noncomputable section

open Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V5.Morse3

section Product

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {f : M → ℝ} {g : N → ℝ} {p₀ : M} {q₀ : N}

attribute [local instance low] chartedSpaceProd
attribute [local instance] isManifold_chartedSpaceProd

omit [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] in
/-- Index zero of a separated sum forces index zero in both factors; hence uniqueness
of the index-zero critical point is preserved by products. -/
theorem unique_index_zero_prod (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, F) g)
    (huf : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f p = 0 → p = p₀)
    (hug : ∀ q, mfderiv 𝓘(ℝ, F) 𝓘(ℝ) g q = 0 →
      manifoldMorseIndex 𝓘(ℝ, F) g q = 0 → q = q₀)
    (p : M × N) (hp : mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ)
      (f ∘ Prod.fst + g ∘ Prod.snd) p = 0)
    (hi : manifoldMorseIndex 𝓘(ℝ, E × F)
      (f ∘ Prod.fst + g ∘ Prod.snd) p = 0) : p = (p₀, q₀) := by
  have hc := (mfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd
    (hf.contMDiff.mdifferentiable (by simp) p.1)
    (hg.contMDiff.mdifferentiable (by simp) p.2)).1 hp
  rw [manifoldMorseIndex_comp_fst_add_comp_snd_chartedSpaceProd
    (hf.contMDiff.of_le (by simp) p.1) (hg.contMDiff.of_le (by simp) p.2),
    Nat.add_eq_zero_iff] at hi
  exact Prod.ext (huf p.1 hc.1 hi.1) (hug p.2 hc.2 hi.2)

omit [TopologicalSpace M] [TopologicalSpace N] in
/-- A separated sum has a strict global minimum at the pair of strict global minima. -/
theorem strict_minimum_prod (hf : ∀ p, p ≠ p₀ → f p₀ < f p)
    (hg : ∀ q, q ≠ q₀ → g q₀ < g q) (p : M × N) (hp : p ≠ (p₀, q₀)) :
    f p₀ + g q₀ < f p.1 + g p.2 := by
  by_cases h₁ : p.1 = p₀
  · have h₂ : p.2 ≠ q₀ := fun h ↦ hp (Prod.ext h₁ h)
    rw [h₁]
    exact add_lt_add_right (hg _ h₂) _
  · have h₂ : g q₀ ≤ g p.2 := by
      by_cases h : p.2 = q₀
      · rw [h]
      · exact (hg _ h).le
    exact add_lt_add_of_lt_of_le (hf _ h₁) h₂

/-- The product construction supplies Morse--Smale transversality and a unique
index-zero critical point on the same function and field. -/
theorem morseSmale_unique_minimum_prod [CompactSpace M] [T2Space M]
    [CompactSpace N] [T2Space N]
    {A : (p : M) → TangentSpace 𝓘(ℝ, E) p}
    {B : (q : N) → TangentSpace 𝓘(ℝ, F) q}
    (hf : IsMorse 𝓘(ℝ, E) f) (hg : IsMorse 𝓘(ℝ, F) g)
    (hA : IsAdaptedPseudoGradient f A) (hB : IsAdaptedPseudoGradient g B)
    (hAs : hA.IsMorseSmale) (hBs : hB.IsMorseSmale)
    (huf : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f p = 0 → p = p₀)
    (hug : ∀ q, mfderiv 𝓘(ℝ, F) 𝓘(ℝ) g q = 0 →
      manifoldMorseIndex 𝓘(ℝ, F) g q = 0 → q = q₀) :
    (hA.prod hB).IsMorseSmale ∧
      ∀ p, mfderiv 𝓘(ℝ, E × F) 𝓘(ℝ) (f ∘ Prod.fst + g ∘ Prod.snd) p = 0 →
        manifoldMorseIndex 𝓘(ℝ, E × F) (f ∘ Prod.fst + g ∘ Prod.snd) p = 0 →
        p = (p₀, q₀) :=
  ⟨hAs.prod hBs, unique_index_zero_prod hf hg huf hug⟩

end Product

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

omit [FiniteDimensional ℝ E] in
/-- On every positive-dimensional sphere the south pole is the only index-zero
critical point of the height function. In particular this covers S¹ and S². -/
theorem sphereHeight_unique_index_zero (hn : n ≠ 0) (v : sphere (0 : E) 1)
    (p : sphere (0 : E) 1) (hp : mfderiv (𝓡 n) 𝓘(ℝ) (sphereHeight v) p = 0)
    (hi : manifoldMorseIndex (𝓡 n) (sphereHeight v) p = 0) : p = -v := by
  rcases (mfderiv_sphereHeight_eq_zero_iff v p).1 hp with h | h
  · rw [h, manifoldMorseIndex_sphereHeight_self] at hi
    exact (hn hi).elim
  · exact h

/-- The sphere metric of MOR2 also has a unique index-zero critical point, for the
same height function. No generic choice of a Morse function is used. -/
theorem exists_sphereHeight_morseSmale_unique_minimum (hn : n ≠ 0)
    (v : sphere (0 : E) 1) :
    ∃ (b : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun p : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) p))
      (A : (p : sphere (0 : E) 1) → TangentSpace (𝓡 n) p),
      (∀ p w, b.inner p (A p) w = -(mfderiv (𝓡 n) 𝓘(ℝ) (sphereHeight v) p w)) ∧
      ∃ hA : IsAdaptedPseudoGradient (sphereHeight v) A,
        hA.IsMorseSmale ∧ ∀ p,
          mfderiv (𝓡 n) 𝓘(ℝ) (sphereHeight v) p = 0 →
          manifoldMorseIndex (𝓡 n) (sphereHeight v) p = 0 → p = -v := by
  obtain ⟨b, A, hb, hA, hs⟩ := exists_sphereHeight_morseSmale_metric (n := n) v
  exact ⟨b, A, hb, hA, hs, sphereHeight_unique_index_zero (n := n) hn v⟩

end Sphere

end JainFirst.Floer.V5.Morse3

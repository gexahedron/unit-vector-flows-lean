module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UnitInterval

/-!
# Scalar extensions with common end values

Four compatible continuous paths admit an explicit extension to the square.
Only the boundary paths must avoid zero; the extension may vanish in the
interior. Two pairs of nonzero horizontal paths with the same endpoints can
therefore be completed with the same nonzero vertical paths.
-/

@[expose] public noncomputable section

open scoped unitInterval

namespace JainFirst

/-- The four edges of the closed unit square. -/
def unitSquareBoundary : Set (I × I) :=
  {q | q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An explicit continuous extension of compatible boundary paths. -/
def squareBoundaryExtension (bottom top left right : C(I, E)) : C(I × I, E) where
  toFun q :=
    (1 - (q.2 : ℝ)) • bottom q.1 + (q.2 : ℝ) • top q.1 +
      (1 - (q.1 : ℝ)) • left q.2 + (q.1 : ℝ) • right q.2 -
      (1 - (q.1 : ℝ)) • ((1 - (q.2 : ℝ)) • left 0 + (q.2 : ℝ) • left 1) -
      (q.1 : ℝ) • ((1 - (q.2 : ℝ)) • right 0 + (q.2 : ℝ) • right 1)
  continuous_toFun := by fun_prop

theorem squareBoundaryExtension_bottom (bottom top left right : C(I, E)) (s : I) :
    squareBoundaryExtension bottom top left right (s, 0) = bottom s := by
  simp only [squareBoundaryExtension, ContinuousMap.coe_mk, Set.Icc.coe_zero,
    sub_zero, one_smul, zero_smul, add_zero]
  abel

theorem squareBoundaryExtension_top (bottom top left right : C(I, E)) (s : I) :
    squareBoundaryExtension bottom top left right (s, 1) = top s := by
  simp only [squareBoundaryExtension, ContinuousMap.coe_mk, Set.Icc.coe_one,
    sub_self, zero_smul, one_smul, zero_add]
  abel

theorem squareBoundaryExtension_left (bottom top left right : C(I, E))
    (h₀ : bottom 0 = left 0) (h₁ : top 0 = left 1) (t : I) :
    squareBoundaryExtension bottom top left right (0, t) = left t := by
  simp only [squareBoundaryExtension, ContinuousMap.coe_mk, Set.Icc.coe_zero,
    sub_zero, one_smul, zero_smul, add_zero, h₀, h₁]
  abel

theorem squareBoundaryExtension_right (bottom top left right : C(I, E))
    (h₀ : bottom 1 = right 0) (h₁ : top 1 = right 1) (t : I) :
    squareBoundaryExtension bottom top left right (1, t) = right t := by
  simp only [squareBoundaryExtension, ContinuousMap.coe_mk, Set.Icc.coe_one,
    sub_self, zero_smul, one_smul, add_zero, sub_zero, h₀, h₁]
  abel

/-- A nonzero scalar path between any two nonzero complex numbers. -/
theorem exists_nonzeroComplexPath (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ p : C(I, ℂ), p 0 = a ∧ p 1 = b ∧ ∀ t, p t ≠ 0 := by
  let γ := (PathConnectedSpace.joined (Units.mk0 a ha) (Units.mk0 b hb)).somePath
  refine ⟨⟨fun t ↦ (γ t : ℂ), by fun_prop⟩, ?_, ?_, ?_⟩
  · change ((γ 0 : ℂˣ) : ℂ) = a
    rw [γ.source]
    rfl
  · change ((γ 1 : ℂˣ) : ℂ) = b
    rw [γ.target]
    rfl
  · intro t
    exact (γ t).ne_zero

/-- Nonzero horizontal paths with matching endpoints can be extended over two
squares using identical nonzero end paths. The extension requires no choice
of a logarithm and no nonvanishing extension over the interior. -/
theorem exists_commonEndSquareExtensions (a₀ a₁ b₀ b₁ : C(I, ℂ))
    (ha₀ : ∀ s, a₀ s ≠ 0) (ha₁ : ∀ s, a₁ s ≠ 0)
    (hb₀ : ∀ s, b₀ s ≠ 0) (hb₁ : ∀ s, b₁ s ≠ 0)
    (h₀ : a₀ 0 = b₀ 0 ∧ a₁ 0 = b₁ 0)
    (h₁ : a₀ 1 = b₀ 1 ∧ a₁ 1 = b₁ 1) :
    ∃ f g : C(I × I, ℂ),
      (∀ s, f (s, 0) = a₀ s) ∧ (∀ s, f (s, 1) = a₁ s) ∧
      (∀ s, g (s, 0) = b₀ s) ∧ (∀ s, g (s, 1) = b₁ s) ∧
      (∀ t, f (0, t) = g (0, t)) ∧ (∀ t, f (1, t) = g (1, t)) ∧
      (∀ q ∈ unitSquareBoundary, f q ≠ 0 ∧ g q ≠ 0) := by
  obtain ⟨left, hl₀, hl₁, hl⟩ := exists_nonzeroComplexPath (a₀ 0) (a₁ 0) (ha₀ 0) (ha₁ 0)
  obtain ⟨right, hr₀, hr₁, hr⟩ := exists_nonzeroComplexPath (a₀ 1) (a₁ 1) (ha₀ 1) (ha₁ 1)
  let f := squareBoundaryExtension a₀ a₁ left right
  let g := squareBoundaryExtension b₀ b₁ left right
  have hf₀ (s : I) : f (s, 0) = a₀ s := squareBoundaryExtension_bottom ..
  have hf₁ (s : I) : f (s, 1) = a₁ s := squareBoundaryExtension_top ..
  have hg₀ (s : I) : g (s, 0) = b₀ s := squareBoundaryExtension_bottom ..
  have hg₁ (s : I) : g (s, 1) = b₁ s := squareBoundaryExtension_top ..
  have hfl (t : I) : f (0, t) = left t :=
    squareBoundaryExtension_left _ _ _ _ hl₀.symm hl₁.symm t
  have hgl (t : I) : g (0, t) = left t :=
    squareBoundaryExtension_left _ _ _ _ (h₀.1.symm.trans hl₀.symm)
      (h₀.2.symm.trans hl₁.symm) t
  have hfr (t : I) : f (1, t) = right t :=
    squareBoundaryExtension_right _ _ _ _ hr₀.symm hr₁.symm t
  have hgr (t : I) : g (1, t) = right t :=
    squareBoundaryExtension_right _ _ _ _ (h₁.1.symm.trans hr₀.symm)
      (h₁.2.symm.trans hr₁.symm) t
  refine ⟨f, g, hf₀, hf₁, hg₀, hg₁, fun t ↦ (hfl t).trans (hgl t).symm,
    fun t ↦ (hfr t).trans (hgr t).symm, ?_⟩
  rintro ⟨s, t⟩ (hs | hs | ht | ht)
  · dsimp only at hs
    subst s
    rw [hfl, hgl]
    exact ⟨hl t, hl t⟩
  · dsimp only at hs
    subst s
    rw [hfr, hgr]
    exact ⟨hr t, hr t⟩
  · dsimp only at ht
    subst t
    rw [hf₀, hg₀]
    exact ⟨ha₀ s, hb₀ s⟩
  · dsimp only at ht
    subst t
    rw [hf₁, hg₁]
    exact ⟨ha₁ s, hb₁ s⟩

end JainFirst

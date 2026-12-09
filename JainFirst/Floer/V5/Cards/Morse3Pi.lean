module

public import JainFirst.Floer.V5.Cards.Morse3Products
public import JainFirst.Floer.V5.Cards.Morse3Models
public import TauCeti.Geometry.Manifold.Diffeomorph.Pi
import all TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import all Mathlib.Geometry.Manifold.ChartedSpace
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.Diffeomorph
import all TauCeti.Geometry.Manifold.Diffeomorph.Pi

/-!
# Morse--Smale models on finite products

The sum of copies of one Morse function with a Morse--Smale adapted field has a
Morse--Smale adapted field on every finite product, using its actual product atlas.
Uniqueness of the index-zero critical point is preserved, including the empty product.
The proof splits finite tuples, applies the binary product theorem, and transports
the field through the smooth splitting map.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5.Morse3

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The actual finite product model with corners. -/
abbrev piModel (E ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] :=
  ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ, E)

/-- Its canonical self-modelled copy, without changing the product atlas on the original type. -/
abbrev PiSpace (E M ι : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] :=
  BoundarylessModel (piModel E ι) (ι → M)

local instance {ι : Type*} [Fintype ι] [CompactSpace M] : CompactSpace (PiSpace E M ι) :=
  (BoundarylessModel.homeomorph (piModel E ι) (ι → M)).compactSpace

local instance {ι : Type*} [Fintype ι] [T2Space M] : T2Space (PiSpace E M ι) :=
  (BoundarylessModel.homeomorph (piModel E ι) (ι → M)).t2Space

/-- The sum function on the canonical product copy. -/
@[expose]
def piFunction {ι : Type*} [Fintype ι] (f : M → ℝ) (p : PiSpace E M ι) : ℝ :=
  ∑ i, f ((BoundarylessModel.homeomorph (piModel E ι) (ι → M)).symm p i)

/-- The constant tuple at a chosen factor point, on the same canonical copy. -/
@[expose]
def piPoint {ι : Type*} [Fintype ι] (p₀ : M) : PiSpace E M ι :=
  BoundarylessModel.homeomorph (piModel E ι) (ι → M) (fun _ ↦ p₀)

attribute [local instance low] chartedSpaceProd
attribute [local instance] isManifold_chartedSpaceProd

private def splitPi (n : ℕ) :
    PiSpace E M (Fin (n + 1)) ≃ₘ⟮𝓘(ℝ, Fin (n + 1) → E),
      𝓘(ℝ, (Fin n → E) × E)⟯ (PiSpace E M (Fin n) × M) := by
  let e := ((BoundarylessModel.diffeomorph (piModel E (Fin (n + 1)))
    (M := Fin (n + 1) → M) ∞).symm.trans
      (Diffeomorph.piSnoc (fun _ : Fin (n + 1) ↦ 𝓘(ℝ, E))
        (fun _ ↦ M) ∞).symm).trans
    ((BoundarylessModel.diffeomorph (piModel E (Fin n)) (M := Fin n → M) ∞).prodCongr
      (Diffeomorph.refl 𝓘(ℝ, E) M ∞))
  exact
    { toEquiv := e.toEquiv
      contMDiff_toFun := by
        have h : ContMDiff 𝓘(ℝ, Fin (n + 1) → E)
            (𝓘(ℝ, Fin n → E).prod 𝓘(ℝ, E)) ∞
            (fun p : PiSpace E M (Fin (n + 1)) ↦
              (BoundarylessModel.homeomorph (piModel E (Fin n)) (Fin n → M)
                (Fin.init (p : Fin (n + 1) → M)), (p : Fin (n + 1) → M) (Fin.last n))) :=
          e.contMDiff
        rw [← modelWithCornersSelf_prod] at h
        exact h
      contMDiff_invFun := by
        have h : ContMDiff (𝓘(ℝ, Fin n → E).prod 𝓘(ℝ, E))
            𝓘(ℝ, Fin (n + 1) → E) ∞
            (fun p : PiSpace E M (Fin n) × M ↦
              BoundarylessModel.homeomorph (piModel E (Fin (n + 1))) (Fin (n + 1) → M)
                (Fin.snoc (p.1 : Fin n → M) p.2)) := e.symm.contMDiff
        rw [← modelWithCornersSelf_prod] at h
        exact h }

private theorem splitPi_function (f : M → ℝ) (n : ℕ) :
    (piFunction (E := E) f ∘ Prod.fst + f ∘ Prod.snd) ∘ splitPi (E := E) (M := M) n =
      piFunction (ι := Fin (n + 1)) (E := E) f := by
  funext p
  change (∑ i : Fin n, f ((p : Fin (n + 1) → M) i.castSucc)) +
    f ((p : Fin (n + 1) → M) (Fin.last n)) = ∑ i, f ((p : Fin (n + 1) → M) i)
  exact (Fin.sum_univ_castSucc (fun i : Fin (n + 1) ↦ f ((p : Fin (n + 1) → M) i))).symm

private theorem splitPi_point (p₀ : M) (n : ℕ) :
    splitPi (E := E) (M := M) n (piPoint (ι := Fin (n + 1)) (E := E) p₀) =
      (piPoint (ι := Fin n) (E := E) p₀, p₀) := by
  rfl

omit [ChartedSpace E M] in
/-- Strict global minimality is preserved by every finite product, including the empty one. -/
theorem piFunction_strict_minimum {ι : Type*} [Fintype ι] {f : M → ℝ} {p₀ : M}
    (hf : ∀ p, p ≠ p₀ → f p₀ < f p) (p : PiSpace E M ι)
    (hp : p ≠ piPoint (ι := ι) (E := E) p₀) :
    piFunction (ι := ι) (E := E) f (piPoint (ι := ι) (E := E) p₀) <
      piFunction (ι := ι) (E := E) f p := by
  classical
  have hne : ∃ i, (BoundarylessModel.homeomorph (piModel E ι) (ι → M)).symm p i ≠ p₀ := by
    by_contra h
    push Not at h
    apply hp
    apply (BoundarylessModel.homeomorph (piModel E ι) (ι → M)).symm.injective
    exact funext h
  obtain ⟨i, hi⟩ := hne
  apply Finset.sum_lt_sum
  · intro j _
    change f p₀ ≤ f ((p : ι → M) j)
    by_cases hj : (p : ι → M) j = p₀
    · rw [hj]
    · exact (hf _ hj).le
  · exact ⟨i, Finset.mem_univ i, hf _ hi⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

private theorem exists_fin_model {f : M → ℝ} {p₀ : M}
    {X : (p : M) → TangentSpace 𝓘(ℝ, E) p} (hf : IsMorse 𝓘(ℝ, E) f)
    (hX : IsAdaptedPseudoGradient f X) (hs : hX.IsMorseSmale)
    (hu : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f p = 0 → p = p₀) (n : ℕ) :
    ∃ Y : (p : PiSpace E M (Fin n)) → TangentSpace 𝓘(ℝ, Fin n → E) p,
      IsMorse 𝓘(ℝ, Fin n → E) (piFunction (ι := Fin n) (E := E) f) ∧
      (∀ p, mfderiv 𝓘(ℝ, Fin n → E) 𝓘(ℝ) (piFunction (ι := Fin n) (E := E) f) p = 0 →
        manifoldMorseIndex 𝓘(ℝ, Fin n → E) (piFunction (ι := Fin n) (E := E) f) p = 0 →
        p = piPoint (ι := Fin n) (E := E) p₀) ∧
        ∃ hY : IsAdaptedPseudoGradient (piFunction (ι := Fin n) (E := E) f) Y,
        hY.IsMorseSmale := by
  induction n with
  | zero =>
    have hf₀ : IsMorse 𝓘(ℝ, Fin 0 → E) (piFunction (ι := Fin 0) (E := E) f) :=
      isMorse_of_subsingleton
    obtain ⟨Y, hY⟩ := hf₀.exists_isAdaptedPseudoGradient
    refine ⟨Y, hf₀, fun p _ _ ↦ ?_, hY,
      IsAdaptedPseudoGradient.IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank
        hf₀ fun p _ ↦ Or.inr ?_⟩
    · exact (BoundarylessModel.homeomorph (piModel E (Fin 0)) (Fin 0 → M)).symm.injective
        (funext fun i ↦ i.elim0)
    · have h := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, Fin 0 → E))
        (f := piFunction (ι := Fin 0) (E := E) f) (x := p)
      have hd : Module.finrank ℝ (Fin 0 → E) = 0 :=
        Module.finrank_zero_iff.2 inferInstance
      rw [hd] at h ⊢
      exact Nat.eq_zero_of_le_zero h
  | succ n ih =>
    obtain ⟨Y, hfY, huY, hY, hsY⟩ := ih
    let e := splitPi (E := E) (M := M) n
    rw [← splitPi_function f n]
    let hZ := adapted_mpullback_models (hY.prod hX) e
    refine ⟨_, isMorse_comp_models (hfY.comp_fst_add_comp_snd_chartedSpaceProd hf) e,
      ?_, hZ, morseSmale_mpullback_models (hY.prod hX) e (hsY.prod hs)⟩
    intro p hp hi
    have hc := mem_criticalPoints_iff_mfderiv_eq_zero.1
      (((e.isLocalDiffeomorph p).mem_criticalPoints_comp_iff (by simp)).1
        (mem_criticalPoints_iff_mfderiv_eq_zero.2 hp))
    rw [index_comp_models e
      ((hfY.comp_fst_add_comp_snd_chartedSpaceProd hf).contMDiff.of_le (by simp) _) hc] at hi
    have h := unique_index_zero_prod hfY hf huY hu (e p) hc hi
    exact e.injective (h.trans (splitPi_point p₀ n).symm)

private def originalReindex {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ι ≃ κ) :
    (ι → M) ≃ₘ⟮piModel E ι, piModel E κ⟯ (κ → M) where
  toEquiv := Equiv.arrowCongr s (Equiv.refl M)
  contMDiff_toFun := contMDiff_pi_iff.2 fun k ↦ contMDiff_apply (i := s.symm k)
  contMDiff_invFun := contMDiff_pi_iff.2 fun i ↦ contMDiff_apply (i := s i)

private def reindexPi {ι κ : Type*} [Fintype ι] [Fintype κ] (s : ι ≃ κ) :
    PiSpace E M ι ≃ₘ⟮𝓘(ℝ, ι → E), 𝓘(ℝ, κ → E)⟯ PiSpace E M κ :=
  ((BoundarylessModel.diffeomorph (piModel E ι) (M := ι → M) ∞).symm.trans
    (originalReindex (E := E) (M := M) s)).trans
      (BoundarylessModel.diffeomorph (piModel E κ) (M := κ → M) ∞)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] in
private theorem reindexPi_function {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι ≃ κ) (f : M → ℝ) :
    piFunction (ι := κ) (E := E) f ∘ reindexPi (E := E) (M := M) s =
      piFunction (ι := ι) (E := E) f := by
  funext p
  change (∑ k, f ((p : ι → M) (s.symm k))) = ∑ i, f ((p : ι → M) i)
  exact Equiv.sum_comp s.symm (fun i : ι ↦ f ((p : ι → M) i))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] in
private theorem reindexPi_point {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s : ι ≃ κ) (p₀ : M) :
    reindexPi (E := E) (M := M) s (piPoint (ι := ι) (E := E) p₀) =
      piPoint (ι := κ) (E := E) p₀ := by
  rfl

/-- The sum on an arbitrary finite product has a Morse--Smale adapted field and a
unique index-zero critical point whenever the factor does. Empty products are included. -/
theorem exists_pi_morseSmale_unique_index_zero {ι : Type*} [Fintype ι]
    {f : M → ℝ} {p₀ : M} {X : (p : M) → TangentSpace 𝓘(ℝ, E) p}
    (hf : IsMorse 𝓘(ℝ, E) f) (hX : IsAdaptedPseudoGradient f X) (hs : hX.IsMorseSmale)
    (hu : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f p = 0 → p = p₀) :
    ∃ Y : (p : PiSpace E M ι) → TangentSpace 𝓘(ℝ, ι → E) p,
      IsMorse 𝓘(ℝ, ι → E) (piFunction (ι := ι) (E := E) f) ∧
      (∀ p, mfderiv 𝓘(ℝ, ι → E) 𝓘(ℝ) (piFunction (ι := ι) (E := E) f) p = 0 →
        manifoldMorseIndex 𝓘(ℝ, ι → E) (piFunction (ι := ι) (E := E) f) p = 0 →
        p = piPoint (ι := ι) (E := E) p₀) ∧
        ∃ hY : IsAdaptedPseudoGradient (piFunction (ι := ι) (E := E) f) Y,
        hY.IsMorseSmale := by
  classical
  obtain ⟨Y, hfY, huY, hY, hsY⟩ := exists_fin_model hf hX hs hu (Fintype.card ι)
  let s := Fintype.equivFin ι
  let e := reindexPi (E := E) (M := M) s
  rw [← reindexPi_function s f]
  refine ⟨_, isMorse_comp_models hfY e, ?_, adapted_mpullback_models hY e,
    morseSmale_mpullback_models hY e hsY⟩
  intro p hp hi
  have hc := mem_criticalPoints_iff_mfderiv_eq_zero.1
    (((e.isLocalDiffeomorph p).mem_criticalPoints_comp_iff (by simp)).1
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 hp))
  rw [index_comp_models e (hfY.contMDiff.of_le (by simp) _) hc] at hi
  exact e.injective ((huY _ hc hi).trans (reindexPi_point s p₀).symm)

end JainFirst.Floer.V5.Morse3

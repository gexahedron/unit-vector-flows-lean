module

public import TauCeti.Algebra.Homology.SquareZero

/-!
# M4.1: an evaluation criterion for bijectivity on homology

Gate 7 proves bijectivity of the torus cohomology map of the own-count functor by composing
the actual unary component `Φ : A → E` (source chords to matrix-factorization cochains) with
an evaluation chain map `Ψ : E → B`. This file contains the two purely homological steps:

* if `Ψ` and `Ψ ∘ Φ` induce bijections on homology, so does `Φ`;
* chain-level form: if `B` has zero differential, `Ψ ∘ Φ` is a linear bijection and every
  cycle of `E` killed by `Ψ` is a boundary, then `A` has zero differential and `Φ` induces a
  bijection on homology.

No count, geometry or matrix factorization enters. A zero map `Φ` never satisfies the
hypotheses when `A` is nontrivial (`not_bijective_comp_zero`).
-/

public noncomputable section

open LinearMap Function

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false

variable {R A E B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup E] [Module R E] [AddCommGroup B] [Module R B]
  {dA : A →ₗ[R] A} {dE : E →ₗ[R] E} {dB : B →ₗ[R] B}
  (hA : dA ∘ₗ dA = 0) (hE : dE ∘ₗ dE = 0) (hB : dB ∘ₗ dB = 0)
  (Φ : A →ₗ[R] E) (Ψ : E →ₗ[R] B)
  (hΦ : Φ ∘ₗ dA = dE ∘ₗ Φ) (hΨ : Ψ ∘ₗ dE = dB ∘ₗ Ψ)

include hΦ hΨ in
/-- The composite of two chain maps is a chain map. -/
theorem comp_chain : (Ψ ∘ₗ Φ) ∘ₗ dA = dB ∘ₗ (Ψ ∘ₗ Φ) := by
  rw [LinearMap.comp_assoc, hΦ, ← LinearMap.comp_assoc, hΨ, LinearMap.comp_assoc]

/-- **Two-out-of-three on homology.** If an evaluation `Ψ` and the composite `Ψ ∘ Φ` induce
bijections on homology, then `Φ` induces a bijection on homology. -/
theorem homologyMap_bijective_of_comp
    (hΨbij : Bijective (homologyMap Ψ hE hB hΨ))
    (hcomp : Bijective (homologyMap (Ψ ∘ₗ Φ) hA hB (comp_chain Φ Ψ hΦ hΨ))) :
    Bijective (homologyMap Φ hA hE hΦ) := by
  have h : ⇑(homologyMap (Ψ ∘ₗ Φ) hA hB (comp_chain Φ Ψ hΦ hΨ)) =
      ⇑(homologyMap Ψ hE hB hΨ) ∘ ⇑(homologyMap Φ hA hE hΦ) := by
    funext c
    exact (homologyMap_homologyMap Ψ Φ hA hE hB hΦ hΨ c).symm
  rw [h] at hcomp
  exact (Bijective.of_comp_iff' hΨbij _).mp hcomp

/-- With zero target differential, injectivity of `Ψ` on homology is exactly: every cycle
killed by `Ψ` is a boundary. -/
theorem homologyMap_injective_iff_of_zero (hB0 : dB = 0) :
    Injective (homologyMap Ψ hE hB hΨ) ↔ ∀ e ∈ ker dE, Ψ e = 0 → e ∈ range dE := by
  rw [homologyMap_injective_iff]
  refine forall₂_congr fun e _ ↦ ?_
  subst hB0
  simp

include hΦ hΨ in
/-- With zero target differential, a composite that is injective at chain level forces the
source differential to vanish. -/
theorem eq_zero_of_comp_injective (hB0 : dB = 0) (hinj : Injective (Ψ ∘ₗ Φ)) : dA = 0 := by
  ext a
  apply hinj
  have h := LinearMap.congr_fun (comp_chain Φ Ψ hΦ hΨ) a
  rw [hB0] at h
  simpa using h

include hΨ in
/-- **Chain-level evaluation criterion.** Suppose `B` has zero differential, `Ψ ∘ Φ` is a linear
bijection, and every cycle of `E` killed by `Ψ` is a boundary. Then `Φ` induces a bijection on
homology (and, by `eq_zero_of_comp_injective`, the source differential vanishes). -/
theorem homologyMap_bijective_of_evaluation (hB0 : dB = 0)
    (hbij : Bijective (Ψ ∘ₗ Φ))
    (hker : ∀ e ∈ ker dE, Ψ e = 0 → e ∈ range dE) :
    Bijective (homologyMap Φ hA hE hΦ) := by
  have hA0 : dA = 0 := eq_zero_of_comp_injective Φ Ψ hΦ hΨ hB0 hbij.injective
  have hcyc (a : A) : Φ a ∈ ker dE := by
    rw [mem_ker, ← LinearMap.comp_apply, ← hΦ, LinearMap.comp_apply, hA0, LinearMap.zero_apply,
      map_zero]
  refine ⟨(homologyMap_injective_iff Φ hA hE hΦ).2 fun a _ ha ↦ ?_,
    (homologyMap_surjective_iff Φ hA hE hΦ).2 fun e he ↦ ?_⟩
  · obtain ⟨x, hx⟩ := ha
    have h0 : (Ψ ∘ₗ Φ) a = (Ψ ∘ₗ Φ) 0 := by
      rw [LinearMap.comp_apply, ← hx, ← LinearMap.comp_apply Ψ dE, hΨ, hB0]
      simp
    rw [hbij.injective h0]
    exact zero_mem _
  · obtain ⟨a, ha⟩ := hbij.surjective (Ψ e)
    refine ⟨a, by rw [hA0]; exact LinearMap.mem_ker.mpr rfl, hker _ ?_ ?_⟩
    · exact sub_mem he (hcyc a)
    · rw [map_sub, ← LinearMap.comp_apply, ha, sub_self]

/-- Negative control: the zero unary map never satisfies the bijectivity hypothesis on a
nontrivial source. -/
theorem not_bijective_comp_zero [Nontrivial A] :
    ¬ Bijective (Ψ ∘ₗ (0 : A →ₗ[R] E)) := by
  intro h
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact ha (h.injective (by simp))

end JainFirst.Unconditional.Torus

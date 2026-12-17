module

public import JainFirst.Floer.Strip
public import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Chords with zero Hamiltonian

The unperturbed generators are exactly the intersections of the two
Lagrangian boundary conditions.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}

/-- An unperturbed Hamiltonian chord is constant, so it exists exactly when the
two boundary conditions have a common point. -/
theorem nonempty_chord_iff_of_zero_hamiltonian
    (hD : ∀ t x, D.hamiltonian (t, x) = 0) :
    Nonempty (HamiltonianChord D L₀ L₁) ↔ (L₀ ∩ L₁).Nonempty := by
  constructor
  · rintro ⟨⟨x, hx₀, hx₁, hsmooth, heq⟩⟩
    let f : ℝ → M := x ∘ chordParameter
    have hzero (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : mfderiv 𝓘(ℝ) I f t = 0 := by
      have ht' := heq t ht
      rw [show (fun y ↦ D.hamiltonian (t, y)) = fun _ ↦ 0 from funext (hD t),
        SmoothTwoForm.hamiltonianVectorField_const] at ht'
      let A : ℝ →L[ℝ] TangentSpace I (f t) := mfderiv 𝓘(ℝ) I f t
      have hA : A 1 = (0 : ℝ →L[ℝ] TangentSpace I (f t)) 1 := by
        change A 1 = 0
        exact ht'
      exact ContinuousLinearMap.ext_ring hA
    have hcont : Continuous f := x.continuous.comp continuous_projIcc
    have hc : Ioo (0 : ℝ) 1 ⊆ {t | f t = f (1 / 2)} := by
      intro t ht
      exact MDifferentiableOn.apply_eq_of_mfderiv_eq_zero
        ((hsmooth.mdifferentiableOn (by simp)).mono Ioo_subset_Icc_self)
        isOpen_Ioo (convex_Ioo _ _).isPreconnected hzero ht (by norm_num)
    have hall := (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hc
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hall
    have hz := hall (show (0 : ℝ) ∈ Icc 0 1 by simp)
    have ho := hall (show (1 : ℝ) ∈ Icc 0 1 by simp)
    have he : x chordStart = x chordFinish := by
      simpa [f, chordParameter, chordStart, chordFinish, projIcc] using hz.trans ho.symm
    exact ⟨x chordStart, hx₀, he ▸ hx₁⟩
  · rintro ⟨x, hx₀, hx₁⟩
    refine ⟨⟨ContinuousMap.const _ x, hx₀, hx₁, contMDiff_const.contMDiffOn, ?_⟩⟩
    intro t _
    rw [show (fun y ↦ D.hamiltonian (t, y)) = fun _ ↦ 0 from funext (hD t),
      SmoothTwoForm.hamiltonianVectorField_const]
    change mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ x) t (1 : ℝ) = 0
    rw [mfderiv_const]
    rfl

end JainFirst.Floer

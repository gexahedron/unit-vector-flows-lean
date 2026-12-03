module

public import JainFirst.StripGluingInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Component inverses with the physical translation phase

The inverse of a regular index-one component is chosen in the prescribed
phase hyperplane. This choice removes exactly the translation kernel and
gives a two-sided inverse on that hyperplane. The complementary projection
and its norm estimate are explicit, so subsequent splicing can use the
same phase as the original strip chart.
-/

public noncomputable section

open Function Module

namespace JainFirst.Pairwise.TrineGluing

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A nonzero kernel vector spans the entire kernel of an onto Fredholm
operator of index one. -/
theorem ker_eq_translation_span (D : E →L[ℝ] F)
    (hFred : D.IsFredholm) (hOnto : Surjective D) (hIndex : D.index = 1)
    {orbit : E} (hOrbit : orbit ≠ 0) (hKernel : D orbit = 0) :
    D.ker = ℝ ∙ orbit := by
  have := hFred.finite_ker
  have hdim : Module.finrank ℝ D.ker = 1 := by
    rw [ContinuousLinearMap.index_of_surjective D hOnto] at hIndex
    exact_mod_cast hIndex
  exact (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem orbit D.ker).mpr
      (LinearMap.mem_ker.mpr hKernel))
    (by rw [hdim, finrank_span_singleton hOrbit])).symm

/-- The phase-normalized right inverse has the original phase kernel as
its exact range. It also recovers every vector up to its actual translation
component, with a quantitative estimate. No new complement is selected. -/
theorem exists_phase_rightInverse (D : E →L[ℝ] F)
    (hFred : D.IsFredholm) (hOnto : Surjective D) (hIndex : D.index = 1)
    (orbit : E) (slice : E →L[ℝ] ℝ)
    (hOrbit : orbit ≠ 0) (hKernel : D orbit = 0) (hSlice : slice orbit = 1) :
    ∃ Q : F →L[ℝ] E,
      D.comp Q = ContinuousLinearMap.id ℝ F ∧ slice.comp Q = 0 ∧
      Q.comp D = ContinuousLinearMap.id ℝ E - slice.smulRight orbit ∧
      Q.range = slice.ker ∧
      (∀ y x, D x = y → slice x = 0 → x = Q y) ∧
      ∀ x, ‖x‖ ≤ ‖Q‖ * ‖D x‖ + |slice x| * ‖orbit‖ := by
  obtain ⟨Q₀, hQ₀⟩ :=
    StripGluing.exists_rightInverse_of_surjective_fredholm D hFred hOnto
  have hSpan := ker_eq_translation_span D hFred hOnto hIndex hOrbit hKernel
  let Q : F →L[ℝ] E := Q₀ - (slice.comp Q₀).smulRight orbit
  have hDQ : D.comp Q = ContinuousLinearMap.id ℝ F := by
    ext y
    have h := DFunLike.congr_fun hQ₀ y
    simpa [Q, map_sub, hKernel] using h
  have hSQ : slice.comp Q = 0 := by
    ext y
    simp [Q, hSlice]
  have hRecovery (x : E) : Q (D x) = x - slice x • orbit := by
    have hker : x - Q (D x) ∈ D.ker := by
      rw [LinearMap.mem_ker, map_sub]
      have h := DFunLike.congr_fun hDQ (D x)
      change D (Q (D x)) = D x at h
      change D x - D (Q (D x)) = 0
      rw [h, sub_self]
    rw [hSpan, Submodule.mem_span_singleton] at hker
    obtain ⟨a, ha⟩ := hker
    have hphase : a = slice x := by
      have h := congrArg slice ha
      have hq := DFunLike.congr_fun hSQ (D x)
      change slice (Q (D x)) = 0 at hq
      simpa [map_sub, hSlice, hq] using h
    rw [hphase] at ha
    exact eq_sub_iff_add_eq.mpr (by rw [ha]; abel)
  refine ⟨Q, hDQ, hSQ, ?_, ?_, ?_, ?_⟩
  · ext x
    exact hRecovery x
  · apply le_antisymm
    · rintro x ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hSQ y)
    · intro x hx
      refine ⟨D x, ?_⟩
      have hsx : slice x = 0 := hx
      simpa [hsx] using hRecovery x
  · intro y x hDx hSx
    simpa [hDx, hSx] using (hRecovery x).symm
  · intro x
    have hx : x = Q (D x) + slice x • orbit := by
      rw [hRecovery x]
      abel
    calc
      ‖x‖ = ‖Q (D x) + slice x • orbit‖ := congrArg norm hx
      _ ≤ ‖Q (D x)‖ + ‖slice x • orbit‖ := norm_add_le _ _
      _ ≤ ‖Q‖ * ‖D x‖ + |slice x| * ‖orbit‖ := by
        simpa [norm_smul, Real.norm_eq_abs] using
          add_le_add_right (Q.le_opNorm (D x)) ‖slice x • orbit‖

end JainFirst.Pairwise.TrineGluing

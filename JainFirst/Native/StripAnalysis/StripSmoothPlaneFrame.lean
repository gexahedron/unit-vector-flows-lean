module

public import JainFirst.Native.StripAnalysis.StripRelativeSmoothing
public import TauCeti.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Smoothing a frame inside the same moving planes

Projection of an ambient smooth approximation recovers the exact moving plane.
Compactness of the original family gives a uniform Gram-invertibility margin.
-/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

variable {F V : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A continuous frame with compact joint range with its smooth projection admits a smooth
frame of the same plane. Its values on already smooth closed tails can be kept exactly. -/
theorem exists_contDiff_projection_frame_eqOn
    (P : ℝ → V →L[ℝ] V) (hP : ContDiff ℝ ∞ P)
    (A : ℝ → F →L[ℝ] V) (hA : Continuous A) (hPA : ∀ s, P s ∘L A s = A s)
    (hRank : ∀ s, Module.finrank ℝ (P s).range = Module.finrank ℝ F)
    {K : Set ((V →L[ℝ] V) × (F →L[ℝ] V))} (hK : IsCompact K)
    (hRange : range (fun s ↦ (P s, A s)) ⊆ K)
    (hKInj : ∀ x ∈ K, Injective (x.1 ∘L x.2))
    {S U : Set ℝ} (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hAS : ContDiffOn ℝ ∞ A U) :
    ∃ B : ℝ → F →L[ℝ] V, ContDiff ℝ ∞ B ∧
      (∀ s, Injective (B s)) ∧ (∀ s, (B s).range = (P s).range) ∧ EqOn B A S := by
  let C := fun x : (V →L[ℝ] V) × (F →L[ℝ] V) ↦ x.1 ∘L x.2
  have hC : Continuous C := continuous_fst.clm_comp continuous_snd
  let G := fun x ↦ ContinuousLinearMap.adjoint (C x) ∘L C x
  have hG : Continuous G :=
    (ContinuousLinearMap.adjoint.continuous.comp hC).clm_comp hC
  let Ω := {x | IsUnit (G x)}
  have hΩ : IsOpen Ω := Units.isOpen.preimage hG
  have hKΩ : K ⊆ Ω := fun x hx ↦
    (ContinuousLinearMap.isUnit_adjoint_comp_self_iff (C x)).mpr (hKInj x hx)
  obtain ⟨ε, hε, hεΩ⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  obtain ⟨Z, hZ, hClose, hEq, _⟩ := hA.exists_contDiff_approx_and_eqOn (⊤ : ℕ∞)
    continuous_const (fun _ ↦ hε) hS hU hAS
  let B := fun s ↦ P s ∘L Z s
  have hB : ContDiff ℝ ∞ B := hP.clm_comp hZ
  have hInj (s : ℝ) : Injective (B s) := by
    have hmem : (P s, Z s) ∈ Ω := hεΩ (mem_thickening_iff.2
      ⟨(P s, A s), hRange (mem_range_self s), by simpa [Prod.dist_eq] using hClose s⟩)
    exact (ContinuousLinearMap.isUnit_adjoint_comp_self_iff (B s)).mp hmem
  refine ⟨B, hB, hInj, fun s ↦ ?_, fun s hs ↦ ?_⟩
  · apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x, rfl⟩
      exact ⟨Z s x, rfl⟩
    · exact (LinearMap.finrank_range_of_inj (hInj s)).trans (hRank s).symm
  · change P s ∘L Z s = A s
    rw [hEq hs, hPA]

end JainFirst.Native.StripAnalysis


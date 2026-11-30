module

public import JainFirst.Native.StripAnalysis.StripAxisCompactification
public import JainFirst.Native.StripAnalysis.StripPlaneProjectionTails

/-! Exact limits of the moving planes on the real compactification. -/

public noncomputable section

open Filter Function Metric Module Set TauCeti
open scoped Topology

namespace JainFirst.Native.StripAnalysis

open Floer NativeInterface.V2

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Lagrangianity of an actual moving plane persists at an orthogonal-projector
limit of half rank. -/
theorem isLagrangian_of_starProjection_tendsto
    (form : SymplecticForm V) (P : ℝ → Submodule ℝ V) (Q : Submodule ℝ V)
    (hRank : 2 * finrank ℝ Q = finrank ℝ V) {ℓ : Filter ℝ} [ℓ.NeBot]
    (hP : ∀ᶠ s in ℓ, form.IsLagrangian (P s))
    (hLim : Tendsto (fun s ↦ (P s).starProjection) ℓ (𝓝 Q.starProjection)) :
    form.IsLagrangian Q := by
  apply SymplecticForm.IsIsotropic.isLagrangian_of_finrank _ hRank
  apply SymplecticForm.isIsotropic_iff.mpr
  intro x hx y hy
  have hcont : Continuous (fun A : V →L[ℝ] V ↦ form (A x) (A y)) :=
    form.continuous_apply_comp (continuous_id.clm_apply continuous_const)
      (continuous_id.clm_apply continuous_const)
  have hEnd := (hcont.continuousAt (x := Q.starProjection)).tendsto.comp hLim
  rw [(Submodule.starProjection_eq_self_iff).mpr hx,
    (Submodule.starProjection_eq_self_iff).mpr hy] at hEnd
  have heq : (fun s ↦ form ((P s).starProjection x) ((P s).starProjection y)) =ᶠ[ℓ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hP] with s hs
    exact SymplecticForm.isIsotropic_iff.mp hs.isIsotropic _ ((P s).starProjection_apply_mem x)
      _ ((P s).starProjection_apply_mem y)
  exact tendsto_nhds_unique hEnd (tendsto_const_nhds.congr' heq.symm)

/-- The orthogonal projectors, including their actual limiting ranges, give
one continuous family of constant-rank projections on the native closed axis. -/
theorem exists_compactified_plane_projection
    (P : ℝ → Submodule ℝ V) (L U : Submodule ℝ V) (n : ℕ)
    (hP : Continuous (fun s ↦ (P s).starProjection))
    (hL : Tendsto (fun s ↦ (P s).starProjection) atBot (𝓝 L.starProjection))
    (hU : Tendsto (fun s ↦ (P s).starProjection) atTop (𝓝 U.starProjection))
    (hRank : ∀ s, finrank ℝ (P s) = n) (hRankL : finrank ℝ L = n) (hRankU : finrank ℝ U = n) :
    ∃ pbar : C(ChordInterval, V →L[ℝ] V), (∀ s, pbar (stripParameter s) = (P s).starProjection) ∧
      pbar chordStart = L.starProjection ∧ pbar chordFinish = U.starProjection ∧
      ∀ r, IsIdempotentElem (pbar r) ∧ finrank ℝ (pbar r).range = n := by
  obtain ⟨p, hs, hl, hr⟩ := exists_stripAxisCompactification hP hL hU
  refine ⟨p, hs, hl, hr, fun r ↦ ?_⟩
  obtain ⟨a, rfl⟩ := stripEndHomeomorph.surjective r
  induction a using EReal.rec with
  | bot =>
    rw [stripEndHomeomorph_bot, hl]
    exact ⟨L.isIdempotentElem_starProjection, by rw [show L.starProjection.range = L from L.range_starProjection, hRankL]⟩
  | top =>
    rw [stripEndHomeomorph_top, hr]
    exact ⟨U.isIdempotentElem_starProjection, by rw [show U.starProjection.range = U from U.range_starProjection, hRankU]⟩
  | coe s =>
    rw [stripEndHomeomorph_coe, hs]
    exact ⟨(P s).isIdempotentElem_starProjection,
      by rw [show (P s).starProjection.range = P s from (P s).range_starProjection, hRank]⟩

end JainFirst.Native.StripAnalysis


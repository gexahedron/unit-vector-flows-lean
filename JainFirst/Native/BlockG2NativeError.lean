module

public import JainFirst.Native.BlockG2Residual
public import JainFirst.Native.BlockFEnds
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import all JainFirst.Native.BlockG2Residual
import all JainFirst.Native.BlockG2ErrorLp
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.StripGluingLp

/-!
# The actual pregluing error in V2's block target

The old strip measure equals the frozen V2 measure. A fixed finite-dimensional
change of target coordinates then gives an actual `StripLp` representative of
the native manifold equation. The exponentially small error is realized almost
everywhere by the weighted residual in the derivative of the geometric neck
chart. This does not identify a nonlinear section on the full gluing domain.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 TauCeti.Floer TauCeti.StripSobolev
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Slice.Block

/-- The existing strip measure and the literal V2 target measure coincide. -/
theorem stripMeasure_eq_v2 : stripMeasure = volume.restrict openStrip := by
  rw [StripGluing.stripMeasure_eq_openBand]
  congr 1
  ext z
  simp only [StripGluing.openBand, mem_prod, mem_univ, true_and, openStrip, mem_ofPred_eq]

/-- A fixed genuine change from the flattened boundary coordinates to the block model. -/
def blockErrorCoordinates :
    BoundaryCoordinates (finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1))) ≃L[ℝ]
      CornerCoordinates :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [(WithLp.linearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin (finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1)))) ×
        EuclideanSpace ℝ (Fin (finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1)))))).finrank_eq]
    simp [CornerCoordinates, finrank_pi_fintype, finrank_euclideanSpace])

/-- Actual pregluing has exponentially small native residual in the exact V2 target
space and fixed growing weight. Every representative is identified with the geometric
equation in the displayed neck frame; no equation-realization premise is assumed. -/
theorem exists_native_preglueErrorAcceptance {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) {input output : Chord t}
    (u : NativeInterface.Strip (cornerChord p) output)
    (v : NativeInterface.Strip input (cornerChord p)) (σ : ℝ) (hσ : 0 ≤ σ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    let n := finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1))
    ∃ (ψ : PartialDiffeomorph (sphereProductModel (Fin 3))
      𝓘(ℝ, BoundaryCoordinates n) (Fin 3 → UnitSphere) (BoundaryCoordinates n) ∞)
      (P₁ : Submodule ℝ (BoundaryCoordinates n))
      (e : ℝ → NativeInterface.V2.StripLp (E := CornerCoordinates) q),
      p.val ∈ ψ.source ∧ ψ p.val = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (TiltedTorus.vertexTorus t) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage trine P₁ ∧ Disjoint (boundaryPlane n) P₁ ∧
      NativeInterface.PreglueErrorAcceptance e ∧
      let W := fun R ↦ StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
        (stripMap u.map) (stripMap v.map) R
      ∀ᶠ R : ℝ in atTop, (e R : ℝ × ℝ → CornerCoordinates) =ᵐ[volume.restrict openStrip]
        fun z ↦ Real.exp (σ * |z.1|) • blockErrorCoordinates
          (mfderiv (sphereProductModel (Fin 3)) 𝓘(ℝ, BoundaryCoordinates n)
            ψ (W R z) (blockResidual (W R) z)) := by
  obtain ⟨ψ, P₁, e, hp, hzero, hlo, hhi, hdisj, herr, hreal⟩ :=
    exists_growing_preglueErrorAcceptance ht0 ht p u v σ hσ q
  let L := blockErrorCoordinates.toContinuousLinearMap
  let en : ℝ → NativeInterface.V2.StripLp (E := CornerCoordinates) q := fun R ↦
    castLpₗᵢ (𝕜 := ℝ) stripMeasure_eq_v2 (L.compLpL q stripMeasure (e R))
  have hnorm (R : ℝ) : ‖en R‖ ≤ ‖L‖ * ‖e R‖ := by
    change ‖castLpₗᵢ (𝕜 := ℝ) stripMeasure_eq_v2
      (L.compLpL q stripMeasure (e R))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact L.norm_compLp_le (e R)
  have haccept : NativeInterface.PreglueErrorAcceptance en := by
    obtain ⟨C, δ, R₀, hC, hδ, he⟩ := herr
    refine ⟨‖L‖ * C, δ, R₀, mul_nonneg (norm_nonneg _) hC, hδ, fun R hR ↦ ?_⟩
    exact (hnorm R).trans
      ((mul_le_mul_of_nonneg_left (he R hR) (norm_nonneg L)).trans_eq (by ring))
  refine ⟨ψ, P₁, en, hp, hzero, hlo, hhi, hdisj, haccept, ?_⟩
  filter_upwards [hreal, eventually_weightedNeckError_eq_native p ψ hp hzero u v σ]
    with R he hn
  have he' : (e R : ℝ × ℝ → _) =ᵐ[stripMeasure]
      fun z ↦ Real.exp (σ * |z.1|) •
        mfderiv (sphereProductModel (Fin 3)) _ ψ
          (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
            (stripMap u.map) (stripMap v.map) R z)
          (blockResidual (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
            (stripMap u.map) (stripMap v.map) R) z) := he.trans hn
  have hcomp := L.coeFn_compLpL (e R)
  rw [show ae stripMeasure = ae (volume.restrict openStrip) from
    congrArg ae stripMeasure_eq_v2] at he' hcomp
  filter_upwards [he', hcomp] with z hz hc
  change (castLpₗᵢ (𝕜 := ℝ) stripMeasure_eq_v2
    (L.compLpL q stripMeasure (e R)) : ℝ × ℝ → CornerCoordinates) z = _
  rw [coeFn_castLpₗᵢ, hc, hz, map_smul]
  rfl

end JainFirst.Native.BlockG2

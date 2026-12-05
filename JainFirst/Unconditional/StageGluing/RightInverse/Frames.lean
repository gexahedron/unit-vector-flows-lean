module

public import JainFirst.Unconditional.StageGluing.RightInverse.Assembly
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames
public import JainFirst.Native.StripAnalysis.StripThreePieceDefect

/-!
# Frame-level package statements for the spliced comparison

`SplicedComparison` (Interfaces.lean) is split into

* `SplicedFrameData` (**package A**, construction): a family `family R` of restored preglues of the
  literal preglue for `R ≥ start`, and on the three longitudinal patches
  `spatialSpliceFramePatch R i` (`s < -R/16`, `|s| < 7R/16`, `s > R/16`) smooth comparison maps
  `toWhole R i` (model fibre → restored fibre) with pointwise inverses `fromWhole R i`, carrying
  the shifted model trace planes into `restoredPlanes (family R)` and back, with value and first
  derivative bounds `bound₀ … bound₃` fixed before `R`;
* `SplicedFrameData.Defects` (**packages B and C**, exterior conjugacy and middle readback): the
  pointwise symbol defect of each uncut comparison map against the model symbol, after the smooth
  weight transition, tends to zero.

`splicedComparison_of_frameData` (package F, proved here) cuts the comparison maps off with the
three-piece weights (`exists_threeStripFibreMaps`, `norm_threeStripSource_cutoff_symbol_defect`),
exactly as `exists_spatialChordSplice_fixedWeight_rightInverse` does for the local model, so that
`SplicedFrameData` and its `Defects` give `SplicedComparison`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Package A output (frame data).** A family of restored preglues of the literal preglue of
`(u, v)` for `R ≥ start`, and on each longitudinal patch a smooth comparison map from the shifted
model fibre to the restored fibre, with a pointwise inverse, preserving both trace planes in both
directions, with value and derivative bounds fixed before the neck length. On the exterior patches
the intended maps are constant alignments of the model frames; on the middle patch the inverse of
the selected-chart Jacobian read in the restored frame. -/
structure SplicedFrameData {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {δ : ℝ}
    (M : SpliceModels G φ P u v δ) (hs : s ≠ ∅) where
  /-- The neck length from which the family exists. -/
  start : ℝ
  /-- The restored preglues of the literal preglue. -/
  family : ∀ R : ℝ, start ≤ R → RestoredPreglue G φ P u v R δ
  /-- Comparison maps from the three model fibres to the restored fibre. -/
  toWhole : ℝ → Fin 3 → (ℝ × ℝ) →
    (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))
  /-- Their pointwise inverses. -/
  fromWhole : ℝ → Fin 3 → (ℝ × ℝ) →
    (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))
  /-- Value bound of `toWhole`. -/
  bound₀ : ℝ
  /-- Derivative bound of `toWhole`. -/
  bound₁ : ℝ
  /-- Value bound of `fromWhole`. -/
  bound₂ : ℝ
  /-- Derivative bound of `fromWhole`. -/
  bound₃ : ℝ
  bound₀_nonneg : 0 ≤ bound₀
  bound₁_nonneg : 0 ≤ bound₁
  bound₂_nonneg : 0 ≤ bound₂
  bound₃_nonneg : 0 ≤ bound₃
  /-- The frame properties at every sufficiently long neck. -/
  eventually : ∀ᶠ R : ℝ in atTop, ∀ hR : start ≤ R,
    (∀ i, ContDiffOn ℝ ∞ (toWhole R i) (spatialSpliceFramePatch R i ∩ Floer.closedStrip)) ∧
    (∀ i, ContDiffOn ℝ ∞ (fromWhole R i) (spatialSpliceFramePatch R i ∩ Floer.closedStrip)) ∧
    (∀ i s,
      ((s, 0) ∈ spatialSpliceFramePatch R i → MapsTo (toWhole R i (s, 0))
        (shiftedStripPlanes (modelPlanes M hs i) ((![R, 0, -R] : Fin 3 → ℝ) i) false s)
        (restoredPlanes (family R hR) false s)) ∧
      ((s, 1) ∈ spatialSpliceFramePatch R i → MapsTo (toWhole R i (s, 1))
        (shiftedStripPlanes (modelPlanes M hs i) ((![R, 0, -R] : Fin 3 → ℝ) i) true s)
        (restoredPlanes (family R hR) true s))) ∧
    (∀ i s,
      ((s, 0) ∈ spatialSpliceFramePatch R i → MapsTo (fromWhole R i (s, 0))
        (restoredPlanes (family R hR) false s)
        (shiftedStripPlanes (modelPlanes M hs i) ((![R, 0, -R] : Fin 3 → ℝ) i) false s)) ∧
      ((s, 1) ∈ spatialSpliceFramePatch R i → MapsTo (fromWhole R i (s, 1))
        (restoredPlanes (family R hR) true s)
        (shiftedStripPlanes (modelPlanes M hs i) ((![R, 0, -R] : Fin 3 → ℝ) i) true s))) ∧
    (∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip, ∀ x,
      toWhole R i z (fromWhole R i z x) = x) ∧
    (∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip,
      ‖toWhole R i z‖ ≤ bound₀ ∧ ‖fderiv ℝ (toWhole R i) z‖ ≤ bound₁ ∧
        ‖fromWhole R i z‖ ≤ bound₂ ∧ ‖fderiv ℝ (fromWhole R i) z‖ ≤ bound₃)

/-- **Packages B–C output (symbol defects).** For the frame data `D`, the pointwise symbol defect of
each uncut comparison map, between the restored coefficient with its smooth weight transition and
the model symbol at the shifted point, is eventually at most any `ε > 0` on its patch. On the
exterior patches it is the exact frame conjugacy of the coefficients (zero up to the weight
transition); on the middle patch the readback of the restored coefficient in the selected chart. -/
def SplicedFrameData.Defects {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {δ : ℝ}
    {M : SpliceModels G φ P u v δ} {hs : s ≠ ∅} (D : SplicedFrameData M hs) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : D.start ≤ R, ∀ i : Fin 3,
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), z ∈ spatialSpliceFramePatch R i →
      ‖(stripSmoothWeightSpliceSymbol (spliceCoefficient (D.family R hR)) δ z).comp
          (stripFibreJetField (D.toWhole R i) z) -
        (D.toWhole R i z).comp (modelSymbols M hs i (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)))‖ ≤ ε

/-- **Package F (proved).** Frame data with small defects give the spliced comparison. -/
theorem splicedComparison_of_frameData {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {δ : ℝ}
    {M : SpliceModels G φ P u v δ} {hs : s ≠ ∅} (D : SplicedFrameData M hs)
    (hD : D.Defects) : SplicedComparison M hs := by
  let C := 64 * JainFirst.StripGluing.cutoffDerivativeBound
  have hC : 0 ≤ C := mul_nonneg (by norm_num) JainFirst.StripGluing.cutoffDerivativeBound_nonneg
  refine ⟨D.bound₀ + D.bound₁ + C * D.bound₀, D.bound₂, D.start, D.family,
    by have := D.bound₀_nonneg; have := D.bound₁_nonneg; positivity, D.bound₂_nonneg, ?_⟩
  intro ε hε
  let T₀ := max (16 : ℝ) (2 * C * D.bound₀ / ε)
  filter_upwards [eventually_ge_atTop T₀, D.eventually, hD (ε / 2) (half_pos hε)]
    with R hR hData hComp hRs
  obtain ⟨hSmB, hSmC, hBmap, hCmap, hInv, hNorm⟩ := hData hRs
  have h16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := by linarith
  have hSmall : (C / R) * D.bound₀ ≤ ε / 2 := by
    have h := (le_max_right (16 : ℝ) (2 * C * D.bound₀ / ε)).trans hR
    have h' := (div_le_iff₀ hε).1 h
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hR₀).2 (by nlinarith only [h'])
  obtain ⟨b, c, hb, _, hPart, hB⟩ := exists_threeStripFibreMaps (by linarith : 1 ≤ R)
    (fun i ↦ shiftedStripPlanes (modelPlanes M hs i) ((![R, 0, -R] : Fin 3 → ℝ) i))
    (restoredPlanes (D.family R hRs)) (spatialSpliceFramePatch R)
    (isOpen_spatialSpliceFramePatch R)
    (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hR₀)
    (D.toWhole R) (D.fromWhole R) hSmB hSmC hBmap hCmap hInv
    D.bound₀_nonneg D.bound₁_nonneg D.bound₂_nonneg D.bound₃_nonneg
    (fun i z hz ↦ (hNorm i z hz).1) (fun i z hz ↦ (hNorm i z hz).2.1)
    (fun i z hz ↦ (hNorm i z hz).2.2.1) (fun i z hz ↦ (hNorm i z hz).2.2.2) 4
  have hA' : ∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
      stripSmoothWeightSpliceSymbol (spliceCoefficient (D.family R hRs)) δ z (0, w, 0) = w := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae (spliceCoefficient (D.family R hRs)) δ,
      spliceCoefficient_ds (D.family R hRs)] with z hz ha w
    rw [hz, ha, smul_zero, sub_zero]
  refine ⟨b, c, hPart, hB, fun i ↦ ?_⟩
  apply (norm_threeStripSource_cutoff_symbol_defect hR₀ i (b i) (spatialSpliceFramePatch R i)
    (isOpen_spatialSpliceFramePatch R i) (D.toWhole R i) (hb i)
    (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hR₀ i) (hSmB i)
    (stripSmoothWeightSpliceSymbol (spliceCoefficient (D.family R hRs)) δ) (modelSymbols M hs i)
    ((![R, 0, -R] : Fin 3 → ℝ) i) (half_pos hε).le D.bound₀_nonneg
    (fun z hz ↦ (hNorm i z hz).1) hA' (hComp hRs i)).mono
  intro z hz
  exact hz.trans (by dsimp only [C] at hSmall; linarith only [hSmall])

/-- **Assembly from the frame-level packages.** -/
theorem uniformRightInverseProperStage_of_frames {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hD : ModelInversesAll G φ)
    (hFrames : ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
      {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ},
      StageWeight G φ P δ →
      ∀ (s : Finset E) (hs : s ≠ ∅) (input middle output : mixedStageChord G (P.data s) s)
        (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
        ∃ (M : SpliceModels G φ P u v δ) (D : SplicedFrameData M hs), D.Defects) :
    UniformRightInverseProperStage G φ :=
  uniformRightInverseProperStage_of_packages G φ hD (by
    intro a εL F aL P δ hw s hs input middle output u v
    obtain ⟨M, D, hDef⟩ := hFrames P hw s hs input middle output u v
    exact ⟨M, splicedComparison_of_frameData D hDef⟩)

end JainFirst.Unconditional.StageGluing.RightInverse

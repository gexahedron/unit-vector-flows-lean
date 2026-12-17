module

public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
public import JainFirst.Native.StripAnalysis.StripThreePieceFibreMaps
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility

/-! The exact two component frames and the inverse common chord frame
give the three genuine variation maps on the actual glued strip. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 4800000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (E →L[ℝ] E)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ E)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "time" side => (if side = true then (1 : ℝ) else 0)

/-- The actual open domain of each longitudinal comparison. -/
@[expose] def spatialSpliceFramePatch (R : ℝ) (i : Fin 3) : Set Point :=
  ![{z : Point | z.1 < -R/16},{z : Point | |z.1| < 7*R/16},{z : Point | R/16 < z.1}] i

theorem isOpen_spatialSpliceFramePatch (R : ℝ) (i : Fin 3) : IsOpen (spatialSpliceFramePatch R i) := by
  fin_cases i
  · exact isOpen_Iio.preimage continuous_fst
  · exact isOpen_lt continuous_fst.abs continuous_const
  · exact isOpen_Ioi.preimage continuous_fst

theorem tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch {R : ℝ} (hR : 0 < R)
    (i : Fin 3) :
    Prod.fst ⁻¹' tsupport (threeStripSourceWeight R i) ⊆ spatialSpliceFramePatch R i := by
  have h := threeStripSourceWeight_tsupport hR
  intro z hz
  fin_cases i
  · have hz' : z.1 ≤ -3*R/32 := h.1 hz
    change z.1 < -R/16
    linarith
  · obtain ⟨h₀,h₁⟩ := h.2.1 hz
    change |z.1| < 7*R/16
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · have hz' : 3*R/32 ≤ z.1 := h.2.2 hz
    change R/16 < z.1
    linarith

/-- The two original trace fields and the stationary trace pair, each
read in the common longitudinal coordinate on the actual strip. -/
@[expose] def spatialSpliceModelPlanes (P Q : PlaneField) (B : Bool → Submodule ℝ E)
    (R : ℝ) (i : Fin 3) : PlaneField :=
  ![shiftedStripPlanes P R,(fun side _ ↦ B side),shiftedStripPlanes Q (-R)] i

/-- Actual local maps from the comparison frame to the whole strip frame. -/
@[expose] def spatialSpliceToWholeFrame (eL eR : E ≃L[ℝ] E) (J : Point → Endo)
    (i : Fin 3) (z : Point) : Endo :=
  ![eL.symm.toContinuousLinearMap,(J z).inverse,eR.symm.toContinuousLinearMap] i

/-- Exact pointwise inverse maps, on their respective geometric patches. -/
@[expose] def spatialSpliceFromWholeFrame (eL eR : E ≃L[ℝ] E) (J : Point → Endo)
    (i : Fin 3) (z : Point) : Endo :=
  ![eL.toContinuousLinearMap,J z,eR.toContinuousLinearMap] i

/-- On the true whole tube, the three finite patch maps retain the exact
component planes or the common transverse chart planes, respectively. -/
theorem exists_spatialSplice_threeFibreMaps
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) {R : ℝ} (hR : 16 ≤ R)
    (hPlane : ∀ side s, |s| ≤ R/2 →
      chordSplicedPlanes A hσ ψ S T eL eR B R side s =
        (B side).comap (chordSplicedFibreJacobian A hσ ψ S T eL eR R (s,time side)).toLinearMap)
    (hJ : ContDiffOn ℝ ∞ (chordSplicedFibreJacobian A hσ ψ S T eL eR R)
      (spatialSpliceFramePatch R 1 ∩ closedStrip))
    (hInv : ∀ z ∈ spatialSpliceFramePatch R 1 ∩ closedStrip,
      (chordSplicedFibreJacobian A hσ ψ S T eL eR R z).IsInvertible)
    {M₀ M₁ M₂ M₃ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hBv : ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖spatialSpliceToWholeFrame eL eR (chordSplicedFibreJacobian A hσ ψ S T eL eR R) i z‖ ≤ M₀)
    (hBd : ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖fderiv ℝ (spatialSpliceToWholeFrame eL eR (chordSplicedFibreJacobian A hσ ψ S T eL eR R) i) z‖ ≤ M₁)
    (hCv : ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖spatialSpliceFromWholeFrame eL eR (chordSplicedFibreJacobian A hσ ψ S T eL eR R) i z‖ ≤ M₂)
    (hCd : ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖fderiv ℝ (spatialSpliceFromWholeFrame eL eR (chordSplicedFibreJacobian A hσ ψ S T eL eR R) i) z‖ ≤ M₃)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let J := chordSplicedFibreJacobian A hσ ψ S T eL eR R
    let _U := spatialSpliceFramePatch R
    let P' := spatialSpliceModelPlanes P Q B R
    let Q' := chordSplicedPlanes A hσ ψ S T eL eR B R
    ∃ (b : ∀ i, StripFibreMap (P' i) Q') (c : ∀ i, StripFibreMap Q' (P' i)),
      (∀ i, (b i).toFun = fun z ↦ threeStripSourceWeight R i z.1 • spatialSpliceToWholeFrame eL eR J i z) ∧
      (∀ i, (c i).toFun = fun z ↦ threeStripTargetWeight R i z.1 • spatialSpliceFromWholeFrame eL eR J i z) ∧
      (∀ᵐ z ∂ν, ∀ v : E, ∑ i, (b i).toFun z ((c i).toFun z v) = v) ∧
      ∀ i, ‖(b i).sourceMap 0 p‖ ≤ M₀+M₁+(64*cutoffDerivativeBound)*M₀ ∧
        ‖(c i).targetMap p‖ ≤ M₂ := by
  dsimp only
  let J := chordSplicedFibreJacobian A hσ ψ S T eL eR R
  let U := spatialSpliceFramePatch R
  let P' := spatialSpliceModelPlanes P Q B R
  let Q' := chordSplicedPlanes A hσ ψ S T eL eR B R
  have hPos : 0 < R := by linarith
  have hb (i : Fin 3) : ContDiffOn ℝ ∞ (spatialSpliceToWholeFrame eL eR J i) (U i ∩ closedStrip) := by
    fin_cases i
    · exact contDiffOn_const
    · exact hJ.clm_inverse hInv
    · exact contDiffOn_const
  have hc (i : Fin 3) : ContDiffOn ℝ ∞ (spatialSpliceFromWholeFrame eL eR J i) (U i ∩ closedStrip) := by
    fin_cases i
    · exact contDiffOn_const
    · exact hJ
    · exact contDiffOn_const
  have hTrace (i : Fin 3) (side : Bool) (s : ℝ) (hs : (s,time side) ∈ U i) :
      (∀ x, spatialSpliceToWholeFrame eL eR J i (s,time side) x ∈ Q' side s ↔ x ∈ P' i side s) ∧
      (∀ x, spatialSpliceFromWholeFrame eL eR J i (s,time side) x ∈ P' i side s ↔ x ∈ Q' side s) := by
    fin_cases i
    · change s < -R/16 at hs
      have hneg : s ≤ -1 := by linarith
      have hQ : Q' side s = (P side (s+R)).comap eL.toLinearMap := by
        change chordSplicedPlanes A hσ ψ S T eL eR B R side s = _
        rw [chordSplicedPlanes,ite_eq_left hneg]
      rw [hQ]
      exact ⟨fun x ↦ by change eL (eL.symm x) ∈ P side (s+R) ↔ _; rw [eL.apply_symm_apply]; rfl,
        fun x ↦ Iff.rfl⟩
    · change |s| < 7*R/16 at hs
      have hs' : |s| ≤ R/2 := by linarith
      have hz : (s,time side) ∈ closedStrip := by cases side <;> norm_num [closedStrip]
      have hj := hInv (s,time side) ⟨by exact hs,hz⟩
      have hQ : Q' side s = (B side).comap (J (s,time side)).toLinearMap := hPlane side s hs'
      rw [hQ]
      exact ⟨fun x ↦ by change J (s,time side) ((J (s,time side)).inverse x) ∈ B side ↔ x ∈ B side
                        rw [clm_apply_inverse_apply_of_isInvertible hj],
        fun x ↦ Iff.rfl⟩
    · change R/16 < s at hs
      have hpos : 1 ≤ s := by linarith
      have hQ : Q' side s = (Q side (s-R)).comap eR.toLinearMap := by
        change chordSplicedPlanes A hσ ψ S T eL eR B R side s = _
        rw [chordSplicedPlanes,ite_eq_right (by linarith : ¬ s ≤ -1),ite_eq_left hpos]
      rw [hQ]
      exact ⟨fun x ↦ by change eR (eR.symm x) ∈ Q side (s-R) ↔ _; rw [eR.apply_symm_apply]; rfl,
        fun x ↦ Iff.rfl⟩
  have hBmap (i : Fin 3) (s : ℝ) :
      ((s,0) ∈ U i → MapsTo (spatialSpliceToWholeFrame eL eR J i (s,0)) (P' i false s) (Q' false s)) ∧
      ((s,1) ∈ U i → MapsTo (spatialSpliceToWholeFrame eL eR J i (s,1)) (P' i true s) (Q' true s)) :=
    ⟨fun h x hx ↦ ((hTrace i false s h).1 x).2 hx,fun h x hx ↦ ((hTrace i true s h).1 x).2 hx⟩
  have hCmap (i : Fin 3) (s : ℝ) :
      ((s,0) ∈ U i → MapsTo (spatialSpliceFromWholeFrame eL eR J i (s,0)) (Q' false s) (P' i false s)) ∧
      ((s,1) ∈ U i → MapsTo (spatialSpliceFromWholeFrame eL eR J i (s,1)) (Q' true s) (P' i true s)) :=
    ⟨fun h x hx ↦ ((hTrace i false s h).2 x).2 hx,fun h x hx ↦ ((hTrace i true s h).2 x).2 hx⟩
  have hRight (i : Fin 3) (z : Point) (hz : z ∈ U i ∩ closedStrip) (x : E) :
      spatialSpliceToWholeFrame eL eR J i z (spatialSpliceFromWholeFrame eL eR J i z x) = x := by
    fin_cases i
    · exact eL.symm_apply_apply x
    · exact clm_inverse_apply_apply_of_isInvertible (hInv z hz) x
    · exact eR.symm_apply_apply x
  exact exists_threeStripFibreMaps (by linarith : 1 ≤ R) P' Q' U
    (isOpen_spatialSpliceFramePatch R) (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hPos)
    (spatialSpliceToWholeFrame eL eR J) (spatialSpliceFromWholeFrame eL eR J)
    hb hc hBmap hCmap hRight hM₀ hM₁ hM₂ hM₃ hBv hBd hCv hCd p

end JainFirst.Floer.V4

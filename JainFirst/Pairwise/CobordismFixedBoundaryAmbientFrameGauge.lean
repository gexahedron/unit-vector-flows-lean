module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Analysis.RegionalReadoutJets
public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy
import all JainFirst.Native.StripAnalysis.FibrePartition

/-!
# The completed gauge between two prescribed ambient frames

Both frames are retained on the same compactified physical strip.  The
Gram expression uses their original ambient matrices and original model
norm.  Its analytic bounds follow from the closed-square frame record
and the two actual matrix first-jet bounds.  It does not assume a bound
on the gauge, a pointwise inverse, a trace-plane map, or a completed
operator conjugacy.

The boundary planes below are the literal pullbacks of the same two
embedding derivatives.  The completed source map retains the original
weight and all three raw jet slots.  This module does not choose a
replacement strip, frame, brane, tube or weight, and does not by itself
identify a prescribed breaking transport with a separately chosen tube.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreFieldTransport_ae)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

section Evaluation

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem ambientFrameEvaluation_fiberDerivative (p : (E →L[ℝ] W) × E) :
    fiberDerivative (fun q : (E →L[ℝ] W) × E ↦ q.1 q.2) p = p.1 := by
  have hEval : ContDiff ℝ ∞ (fun q : (E →L[ℝ] W) × E ↦ q.1 q.2) :=
    contDiff_fst.clm_apply contDiff_snd
  have h : HasFDerivAt (fun v : E ↦ p.1 v)
      (fiberDerivative (fun q : (E →L[ℝ] W) × E ↦ q.1 q.2) p) p.2 :=
    hasFDerivAt_fiberDerivative _ (hEval.differentiable (by simp) p)
  exact h.unique p.1.hasFDerivAt

end Evaluation

section Frames

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W} {u : C(Square, M)}

/-- Full rank holds at every point of the closed compactified square,
including its ends, because this is an actual tangent frame. -/
theorem CobordismFixedBoundaryAmbientFrame.matrix_injective
    (F : CobordismFixedBoundaryAmbientFrame i u) (q : Square) :
    Injective (F.matrix q) := by
  intro v w h
  apply (F.frame q).injective
  apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (u q)
  exact (F.matrix_eq q v).symm.trans (h.trans (F.matrix_eq q w))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

/-- The actual finite expression, directed from the coordinates of F to
those of G.  No new local inverse is selected. -/
def ambientFrameChange
    (F G : CobordismFixedBoundaryAmbientFrame i u) (z : Point) : E →L[ℝ] E :=
  (cobordismFixedBoundary_smoothLeftInverse (stripMap G.matrix z)).comp
    (stripMap F.matrix z)

/-- The ambient Gram expression is exactly the change of the two original
tangent frames on the same physical fibre. -/
theorem ambientFrameChange_apply
    (F G : CobordismFixedBoundaryAmbientFrame i u) (z : Point) (v : E) :
    ambientFrameChange F G z v =
      (G.frame (stripParameter z.1, chordParameter z.2)).symm
        (F.frame (stripParameter z.1, chordParameter z.2) v) := by
  let q : Square := (stripParameter z.1, chordParameter z.2)
  have hMatrix : G.matrix q ((G.frame q).symm (F.frame q v)) = F.matrix q v := by
    rw [G.matrix_eq, ContinuousLinearEquiv.apply_symm_apply, F.matrix_eq]
  change cobordismFixedBoundary_smoothLeftInverse (G.matrix q) (F.matrix q v) = _
  rw [← hMatrix]
  exact cobordismFixedBoundary_smoothLeftInverse_left
    (G.matrix q) (G.matrix_injective q) _

/-- The reversed original expression is an inverse everywhere; this is
derived from the frame records rather than supplied as an extra premise. -/
theorem ambientFrameChange_leftInverse
    (F G : CobordismFixedBoundaryAmbientFrame i u) (z : Point) (v : E) :
    ambientFrameChange G F z (ambientFrameChange F G z v) = v := by
  rw [ambientFrameChange_apply, ambientFrameChange_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- A prescribed pair of compact actual frames with bounded matrix first
jets has bounded gauge value and full product-rule jet.  Compactness is
used only on the closed, full-rank matrix ranges. -/
theorem ambientFrameChange_memLp
    (F G : CobordismFixedBoundaryAmbientFrame i u) (BF BG : ℝ)
    (hF : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ BF)
    (hG : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap G.matrix) Floer.closedStrip z‖ ≤ BG) :
    ContDiffOn ℝ ∞ (ambientFrameChange F G) Floer.closedStrip ∧
      MemLp (ambientFrameChange F G) ∞ μStrip ∧
      MemLp (stripFibreJetField (ambientFrameChange F G)) ∞ μStrip := by
  let _ : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let R (p : (E →L[ℝ] W) × E) : W := p.1 p.2
  have hR : ContDiff ℝ ∞ R := contDiff_fst.clm_apply contDiff_snd
  let KF : Set ((E →L[ℝ] W) × E) := range F.matrix ×ˢ {(0 : E)}
  let KG : Set ((E →L[ℝ] W) × E) := range G.matrix ×ˢ {(0 : E)}
  have hKF : IsCompact KF := (isCompact_range F.matrix.continuous).prod isCompact_singleton
  have hKG : IsCompact KG := (isCompact_range G.matrix.continuous).prod isCompact_singleton
  have hIF : KF ⊆ {p | Injective (fiberDerivative R p)} := by
    rintro ⟨A, v⟩ ⟨⟨q, rfl⟩, _⟩
    change Injective (fiberDerivative R (F.matrix q, v))
    simpa only [R, ambientFrameEvaluation_fiberDerivative] using F.matrix_injective q
  have hIG : KG ⊆ {p | Injective (fiberDerivative R p)} := by
    rintro ⟨A, v⟩ ⟨⟨q, rfl⟩, _⟩
    change Injective (fiberDerivative R (G.matrix q, v))
    simpa only [R, ambientFrameEvaluation_fiberDerivative] using G.matrix_injective q
  have hRangeF : MapsTo (fun z : Point ↦ (stripMap F.matrix z, (0 : E)))
      Floer.closedStrip KF := by
    intro z _
    exact ⟨mem_range_self (stripParameter z.1, chordParameter z.2), by simp⟩
  have hRangeG : MapsTo (fun z : Point ↦ (stripMap G.matrix z, (0 : E)))
      Floer.closedStrip KG := by
    intro z _
    exact ⟨mem_range_self (stripParameter z.1, chordParameter z.2), by simp⟩
  have hZeroF : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ R (stripMap F.matrix w, 0))
        Floer.closedStrip z‖ ≤ 0 := by
    intro z _
    simp only [R, map_zero, fderivWithin_const_apply, norm_zero, le_refl]
  have hZeroG : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ R (stripMap G.matrix w, 0))
        Floer.closedStrip z‖ ≤ 0 := by
    intro z _
    simp only [R, map_zero, fderivWithin_const_apply, norm_zero, le_refl]
  have h := JainFirst.Analysis.RegionalReadoutJets.readout_frameChange_memLp
    R R hR hR (stripMap F.matrix) (stripMap G.matrix)
    (fun _ : Point ↦ (0 : E)) (fun _ : Point ↦ (0 : E))
    F.matrix_smooth G.matrix_smooth contDiffOn_const contDiffOn_const
    hKF hKG hIF hIG hRangeF hRangeG BF BG 0 0 hF hG hZeroF hZeroG
  have hChange : ambientFrameChange F G =
      (fun z : Point ↦
        (cobordismFixedBoundary_smoothLeftInverse (stripMap G.matrix z)).comp
          (stripMap F.matrix z)) := rfl
  rw [hChange]
  simpa only [R, ambientFrameEvaluation_fiberDerivative] using h

section Boundary

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- Both literal brane derivative ranges are preserved.  No tangent
identification is inferred from equality of supports. -/
theorem ambientFrameChange_mem_tracePlane
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (F G : CobordismFixedBoundaryAmbientFrame i u)
    (side : Bool) (s : ℝ) (v : E) :
    ambientFrameChange F G (s, if side then 1 else 0) v ∈
        cobordismFixedBoundaryTracePlanes j₀ j₁ u G.frame h₀ h₁ side s ↔
      v ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁ side s := by
  have hStart : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have hFinish : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  cases side
  · change G.frame (stripParameter s, chordStart) (ambientFrameChange F G (s, 0) v) ∈
        (mfderiv I₀ I j₀ (h₀ (stripParameter s)).choose).range ↔
      F.frame (stripParameter s, chordStart) v ∈
        (mfderiv I₀ I j₀ (h₀ (stripParameter s)).choose).range
    rw [ambientFrameChange_apply, hStart, ContinuousLinearEquiv.apply_symm_apply]
  · change G.frame (stripParameter s, chordFinish) (ambientFrameChange F G (s, 1) v) ∈
        (mfderiv I₁ I j₁ (h₁ (stripParameter s)).choose).range ↔
      F.frame (stripParameter s, chordFinish) v ∈
        (mfderiv I₁ I j₁ (h₁ (stripParameter s)).choose).range
    rw [ambientFrameChange_apply, hFinish, ContinuousLinearEquiv.apply_symm_apply]

/-- The genuine smooth bounded fibre map obtained from the prescribed
frames, including both boundary components and the actual first jet. -/
def ambientFrameFibreMap
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (F G : CobordismFixedBoundaryAmbientFrame i u) (BF BG : ℝ)
    (hF : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ BF)
    (hG : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap G.matrix) Floer.closedStrip z‖ ≤ BG) :
    StripFibreMap (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁)
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u G.frame h₀ h₁) where
  toFun := ambientFrameChange F G
  smooth := (ambientFrameChange_memLp F G BF BG hF hG).1
  valueBound := (ambientFrameChange_memLp F G BF BG hF hG).2.1
  jetBound := (ambientFrameChange_memLp F G BF BG hF hG).2.2
  mapsPlanes := fun s ↦ ⟨
    fun _ hv ↦ (ambientFrameChange_mem_tracePlane j₀ j₁ h₀ h₁ F G false s _).2 hv,
    fun _ hv ↦ (ambientFrameChange_mem_tracePlane j₀ j₁ h₀ h₁ F G true s _).2 hv⟩

/-- Actual inverse maps on the original weighted completions, with the
unchanged weight and exact full product-rule jet action.  The two matrix
first-jet bounds are geometric inputs, not gauge or inverse premises. -/
theorem exists_ambientFrame_completedEquivalences
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (F G : CobordismFixedBoundaryAmbientFrame i u) (BF BG : ℝ)
    (hF : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ BF)
    (hG : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap G.matrix) Floer.closedStrip z‖ ≤ BG)
    (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁
    let Q := cobordismFixedBoundaryTracePlanes j₀ j₁ u G.frame h₀ h₁
    ∃ (A : StripFibreMap P Q) (B : StripFibreMap Q P)
      (e : StripW1p δ P p ≃L[ℝ] StripW1p δ Q p)
      (t : StripLp (E := E) p ≃L[ℝ] StripLp (E := E) p),
      A.toFun = ambientFrameChange F G ∧ B.toFun = ambientFrameChange G F ∧
      e.toContinuousLinearMap = A.sourceMap δ p ∧
      e.symm.toContinuousLinearMap = B.sourceMap δ p ∧
      t.toContinuousLinearMap = A.targetMap p ∧
      t.symm.toContinuousLinearMap = B.targetMap p ∧
      (∀ v : StripW1p δ P p, (e v).val =ᵐ[μStrip] fun z ↦
        stripFibreJetField (ambientFrameChange F G) z (v.val z)) ∧
      (∀ f : StripLp (E := E) p, t f =ᵐ[μStrip] fun z ↦
        ambientFrameChange F G z (f z)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  dsimp only
  let A := ambientFrameFibreMap j₀ j₁ h₀ h₁ F G BF BG hF hG
  let B := ambientFrameFibreMap j₀ j₁ h₀ h₁ G F BG BF hG hF
  have hBA : ∀ᵐ z ∂μStrip, ∀ v, B.toFun z (A.toFun z v) = v :=
    Filter.Eventually.of_forall fun z v ↦ ambientFrameChange_leftInverse F G z v
  have hAB : ∀ᵐ z ∂μStrip, ∀ v, A.toFun z (B.toFun z v) = v :=
    Filter.Eventually.of_forall fun z v ↦ ambientFrameChange_leftInverse G F z v
  let e := A.sourceEquiv B hBA hAB δ hδ p
  let t := A.targetEquiv B hBA hAB p
  refine ⟨A, B, e, t, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro v
    exact stripFibreFieldTransport_ae A.toFun A.smooth A.jetBound
      δ _ _ A.mapsPlanes p v
  · intro f
    exact A.targetMap_ae p f

end Boundary
end Frames

end JainFirst.Pairwise

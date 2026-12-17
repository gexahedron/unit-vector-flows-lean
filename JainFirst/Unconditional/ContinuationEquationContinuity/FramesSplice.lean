module

public import JainFirst.Unconditional.ContinuationBreakingFrames.SpliceFrames
public import JainFirst.Floer.CompactStripShift

/-!
# Continuity of the literal spliced continuation frame formulas

These lemmas use the explicit `SpliceData.transport` and `splicedMatrix`
formulas.  The family of physical centre maps and its neck/shift parameters
are inputs; continuity of the resulting transport, normalization and exterior
alignments is proved.  No continuity of a chosen frame is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "mid" => stripTransportMidpoint

section OneSphere

variable {A : Type} [TopologicalSpace A]
  {uu vv : C(Square, UnitSphere)}
  {Tu : SphereStripTransport uu} {Tv : SphereStripTransport vv}
  {c : UnitSphere} {f : Fin 3 → ℝ}
  (S : A → SpliceData uu vv)
  (hU : Continuous fun a ↦ (S a).U)
  (hR : Continuous fun a ↦ (S a).R)
  (hG : ∀ a, (S a).Good Tu Tv c f)

include hU hG in
/-- The actual midpoint rotation of the explicit splice is continuous. -/
theorem continuous_splice_align : Continuous fun a ↦ (S a).align c := by
  have hmid : Continuous fun a ↦ rawPt ((S a).U (mid, mid)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_subtype_val.comp (continuous_eval.comp (hU.prodMk continuous_const)))
  exact (contDiffOn_spherePairRotationMatrix (n := 0)).continuousOn.comp_continuous
    (hmid.prodMk continuous_const) fun a ↦ (hG a).2

include hU hR hG in
/-- The literal matrix formula is jointly continuous on parameter × compactified square. -/
theorem continuous_splice_matrixFun :
    Continuous fun p : A × Square ↦ (S p.1).matrixFun Tu Tv c f p.2 := by
  have hraw : Continuous fun p : A × Square ↦ rawPt ((S p.1).U p.2) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_subtype_val.comp
        (continuous_eval.comp ((hU.comp continuous_fst).prodMk continuous_snd)))
  have hs₁ : Continuous fun p : A × Square ↦
      ((lengthShift (S p.1).R p.2.1, p.2.2) : Square) :=
    (continuous_lengthShift.comp
      ((hR.comp continuous_fst).prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  have hs₂ : Continuous fun p : A × Square ↦
      ((lengthShift (-(S p.1).R) p.2.1, p.2.2) : Square) :=
    (continuous_lengthShift.comp
      ((hR.neg.comp continuous_fst).prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  have hin : Continuous fun p : A × Square ↦ (S p.1).input Tu Tv f p.2 :=
    hraw.prodMk (((Tu.matrix.continuous.comp hs₁).matrix_mulVec continuous_const).prodMk
      (((Tv.matrix.continuous.comp hs₂).matrix_mulVec continuous_const).prodMk
        (continuous_spliceCutoff.comp continuous_snd.fst)))
  have hframe : Continuous fun p : A × Square ↦
      spliceFrame (rawPt c) f ((S p.1).input Tu Tv f p.2) :=
    (contDiffOn_spliceFrame _ _).continuousOn.comp_continuous hin
      fun p ↦ SpliceData.input_mem_spliceOpen (hG p.1) p.2
  exact hframe.mul ((continuous_splice_align S hU hG).comp continuous_fst)

include hU hR in
/-- Canonical spliced transports vary continuously in the compact-open topology. -/
theorem continuous_splice_transport (hF : SpliceFixed Tu Tv c f) :
    Continuous fun a ↦ ((S a).transport hF (hG a)).matrix := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_splice_matrixFun S hU hR hG

end OneSphere

section Recentered

variable {A D : Type} [TopologicalSpace A] [Fintype D]
  {a b : C(Square, D → UnitSphere)}
  (Y : A → C(Square, D → UnitSphere)) (R κ : A → ℝ)
  (hY : Continuous Y) (hR : Continuous R) (hκ : Continuous κ)
  (hN : ∀ q, NeckSplice (Y q) a b (R q) (κ q))
  {Tu : ∀ d, SphereStripTransport (stripSphereCoordinate a d)}
  {Tv : ∀ d, SphereStripTransport (stripSphereCoordinate b d)}
  {c : D → UnitSphere}
  (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
  (hG : ∀ q d, (neckSpliceData (hN q) d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d)))

include hY hκ in
/-- Recentering a continuous family gives precisely the centre family used by the splice. -/
theorem continuous_neckSpliceData_U (d : D) :
    Continuous fun q ↦ (neckSpliceData (hN q) d).U := by
  have hs : Continuous fun q ↦ compactStripShift (κ q) (Y q) :=
    continuous_compactStripShift.comp (hκ.prodMk hY)
  have heval : Continuous fun p : A × Square ↦
      compactStripShift (κ p.1) (Y p.1) p.2 d :=
    (continuous_apply d).comp
      (continuous_eval.comp ((hs.comp continuous_fst).prodMk continuous_snd))
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : A × Square ↦ (neckSpliceData (hN p.1) d).U p.2
  simpa only [neckSpliceData_U, stripSphereCoordinate_apply_eq] using heval

include hY hR hκ in
/-- The canonical recentred transport at each sphere factor is continuous. -/
theorem continuous_neckTransport_matrix (d : D) :
    Continuous fun q ↦ (neckTransport (hN q) hF (hG q) d).matrix := by
  exact continuous_splice_transport (fun q ↦ neckSpliceData (hN q) d)
    (continuous_neckSpliceData_U Y R κ hY hκ hN d)
    (hR.div_const 2) (fun q ↦ hG q d) (hF d)

include hY hR hκ in
/-- The evaluation of that transport at the original compactified point is continuous. -/
theorem continuous_neckTransport_backShift (d : D) :
    Continuous fun p : A × Square ↦
      (neckTransport (hN p.1) hF (hG p.1) d).matrix (backShift (κ p.1) p.2) := by
  have hb : Continuous fun p : A × Square ↦ backShift (κ p.1) p.2 :=
    (continuous_lengthShift.comp
      ((hκ.neg.comp continuous_fst).prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  exact continuous_eval.comp
    (((continuous_neckTransport_matrix Y R κ hY hR hκ hN hF hG d).comp continuous_fst).prodMk hb)

variable (ρ : RotationFamily D)

include hY hR hκ in
/-- The midpoint normalization in the literal formula is continuous. -/
theorem continuous_splicedConst (d : D) :
    Continuous fun q ↦ splicedConst ρ (hN q) hF (hG q) d := by
  exact (((continuous_neckTransport_backShift Y R κ hY hR hκ hN hF hG d).comp
    (continuous_id.prodMk continuous_const)).matrix_transpose).mul continuous_const

include hY hR hκ in
/-- The complete rotated frame is continuous uniformly on the compactified square. -/
theorem continuous_splicedMatrix (d : D) :
    Continuous fun q ↦ splicedMatrix ρ (hN q) hF (hG q) d := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (((ρ.smooth d).continuous.comp
      (continuous_subtype_val.comp continuous_snd.snd)).mul
      (continuous_neckTransport_backShift Y R κ hY hR hκ hN hF hG d)).mul
    ((continuous_splicedConst Y R κ hY hR hκ hN hF hG ρ d).comp continuous_fst)

include hY hR hκ in
/-- The left exterior alignment of the same canonical field is continuous. -/
theorem continuous_splicedLeftAlign (d : D) :
    Continuous fun q ↦ leftAlign ρ (hN q) hF (hG q) d := by
  have hal := continuous_splice_align (fun q ↦ neckSpliceData (hN q) d)
    (continuous_neckSpliceData_U Y R κ hY hκ hN d) (fun q ↦ hG q d)
  exact (continuous_const.mul hal).mul
    (continuous_splicedConst Y R κ hY hR hκ hN hF hG ρ d)

include hY hR hκ in
/-- The right exterior alignment of the same canonical field is continuous. -/
theorem continuous_splicedRightAlign (d : D) :
    Continuous fun q ↦ rightAlign ρ (hN q) hF (hG q) d := by
  have hal := continuous_splice_align (fun q ↦ neckSpliceData (hN q) d)
    (continuous_neckSpliceData_U Y R κ hY hκ hN d) (fun q ↦ hG q d)
  exact (continuous_const.mul hal).mul
    (continuous_splicedConst Y R κ hY hR hκ hN hF hG ρ d)

end Recentered

end JainFirst.Unconditional.ContinuationEquationContinuity

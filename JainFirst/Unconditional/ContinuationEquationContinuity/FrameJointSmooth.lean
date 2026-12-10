module

public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesSplice
public import JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice

/-!
# Joint smoothness of the literal normalized frame formula

Midpoint normalization cancels the auxiliary alignment rotation against its
transpose. The actual frame can therefore be read from two evaluations of
the smooth finite splice function. This identity retains the original frame;
it does not replace its chosen normalization.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Native.BlockG2 (lengthShift_stripParameter)
open ContinuationBreakingFrames
open JainFirst.Unconditional.StageGluing.Frames.Transport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "mid" => stripTransportMidpoint

/-- The auxiliary alignment cancels in the original normalized matrix. -/
theorem splice_matrixFun_normalized {u v : C(Square, UnitSphere)}
    (S : SpliceData u v) (Tu : SphereStripTransport u) (Tv : SphereStripTransport v)
    (c : UnitSphere) (f : Fin 3 → ℝ) (hG : S.Good Tu Tv c f) (q q₀ : Square) :
    S.matrixFun Tu Tv c f q * (S.matrixFun Tu Tv c f q₀)ᵀ =
      spliceFrame (rawPt c) f (S.input Tu Tv f q) *
        (spliceFrame (rawPt c) f (S.input Tu Tv f q₀))ᵀ := by
  have hA : S.align c * (S.align c)ᵀ = 1 :=
    mul_transpose_self_of_mem
      (spherePairRotationMatrix_mem_specialOrthogonal (rawPt_dotProduct_self _) hG.2)
  calc
    _ = spliceFrame (rawPt c) f (S.input Tu Tv f q) *
        (S.align c * (S.align c)ᵀ) *
        (spliceFrame (rawPt c) f (S.input Tu Tv f q₀))ᵀ := by
      simp only [SpliceData.matrixFun, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hA, Matrix.mul_one]

variable {D : Type} [Fintype D] {a b : C(Square, D → UnitSphere)}
  (Y : ℝ → C(Square, D → UnitSphere)) (κ : ℝ → ℝ)
  (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate a d))
  (Tv : ∀ d, SphereStripTransport (stripSphereCoordinate b d)) (c : D → UnitSphere)

/-- The exact splice input in the original physical coordinate. -/
def jointSpliceInput (d : D) (p : ℝ × Point) : SpliceInput :=
  (rawPt (stripMap (Y p.1) p.2 d),
    stripMap (Tu d).matrix (p.2.1 - κ p.1 + p.1 / 2, p.2.2) *ᵥ
      ((endLeft (Tu d))ᵀ *ᵥ unitOrtho (c d)),
    stripMap (Tv d).matrix (p.2.1 - κ p.1 - p.1 / 2, p.2.2) *ᵥ
      ((endRight (Tv d))ᵀ *ᵥ unitOrtho (c d)),
    spliceCutoff (stripParameter (p.2.1 - κ p.1)))

/-- Read the normalized frame directly, after the exact alignment cancellation. -/
def jointSplicedMatrix (ρ : RotationFamily D) (d : D) (p : ℝ × Point) : M₃ :=
  ρ.rot d p.2.2 *
    (spliceFrame (rawPt (c d)) (unitOrtho (c d)) (jointSpliceInput Y κ Tu Tv c d p) *
      (spliceFrame (rawPt (c d)) (unitOrtho (c d))
        (jointSpliceInput Y κ Tu Tv c d (p.1,(0,(mid : ℝ)))))ᵀ) *
    (ρ.rot d (mid : ℝ))ᵀ

/-- The joint input is the input of the same original spliced transport. -/
theorem jointSpliceInput_eq {R : ℝ} (hN : NeckSplice (Y R) a b R (κ R))
    (d : D) (z : Point) :
    (neckSpliceData hN d).input (Tu d) (Tv d) (unitOrtho (c d))
      (backShift (κ R) (stripParameter z.1, chordParameter z.2)) =
      jointSpliceInput Y κ Tu Tv c d (R,z) := by
  have hq : backShift (κ R) (stripParameter z.1, chordParameter z.2) =
      (stripParameter (z.1 - κ R), chordParameter z.2) := by
    simp only [backShift, lengthShift_stripParameter, sub_eq_add_neg]
  rw [hq, SpliceData.input_strip (neckSpliceData hN d) (Tu d) (Tv d)
    (unitOrtho (c d)) (z.1 - κ R, z.2)]
  simp only [SpliceData.inputStrip, neckSpliceData_R]
  rw [neckSpliceData_U, stripMap_neck_coordinate]
  simp only [sub_add_cancel, jointSpliceInput]

/-- The literal compactified frame agrees with the joint smooth formula
on the original closed physical strip. -/
theorem jointSplicedMatrix_eq (ρ : RotationFamily D) {R : ℝ}
    (hN : NeckSplice (Y R) a b R (κ R))
    (hF : ∀ d, SpliceFixed (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (hG : ∀ d, (neckSpliceData hN d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (d : D) {z : Point} (hz : z ∈ Floer.closedStrip) :
    splicedMatrix ρ hN hF hG d (stripParameter z.1, chordParameter z.2) =
      jointSplicedMatrix Y κ Tu Tv c ρ d (R,z) := by
  let S := neckSpliceData hN d
  let q := backShift (κ R) (stripParameter z.1, chordParameter z.2)
  let q₀ := backShift (κ R) (mid,mid)
  have ht : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hq₀ : S.input (Tu d) (Tv d) (unitOrtho (c d)) q₀ =
      jointSpliceInput Y κ Tu Tv c d (R,(0,(mid : ℝ))) := by
    simpa only [stripParameter_zero,
      projIcc_of_mem zero_le_one (mid : ChordInterval).property, S, q₀] using
      jointSpliceInput_eq Y κ Tu Tv c hN d (0,(mid : ℝ))
  change ρ.rot d (chordParameter z.2 : ℝ) * S.matrixFun (Tu d) (Tv d) (c d)
    (unitOrtho (c d)) q *
    ((S.matrixFun (Tu d) (Tv d) (c d) (unitOrtho (c d)) q₀)ᵀ *
      (ρ.rot d (mid : ℝ))ᵀ) = _
  rw [ht]
  calc
    _ = ρ.rot d z.2 * (S.matrixFun (Tu d) (Tv d) (c d) (unitOrtho (c d)) q *
        (S.matrixFun (Tu d) (Tv d) (c d) (unitOrtho (c d)) q₀)ᵀ) *
        (ρ.rot d (mid : ℝ))ᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [splice_matrixFun_normalized S (Tu d) (Tv d) (c d) (unitOrtho (c d)) (hG d),
        hq₀, jointSpliceInput_eq Y κ Tu Tv c hN d z]
      rfl

omit [Fintype D] in
/-- Joint smoothness of the actual finite input from the jointly smooth
raw preglue and the fixed smooth component transports. -/
theorem contDiffOn_jointSpliceInput {N : ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hY : ∀ d, ContDiffOn ℝ ∞
      (fun p : ℝ × Point ↦ rawPt (stripMap (Y p.1) p.2 d)) (Ici N ×ˢ Floer.closedStrip))
    (d : D) :
    ContDiffOn ℝ ∞ (jointSpliceInput Y κ Tu Tv c d) (Ici N ×ˢ Floer.closedStrip) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ p.2.1 - κ p.1) :=
    (contDiff_fst.comp contDiff_snd).sub (hκ.comp contDiff_fst)
  have hleft : ContDiff ℝ ∞ (fun p : ℝ × Point ↦
      (p.2.1 - κ p.1 + p.1 / 2, p.2.2)) :=
    (hs.add (contDiff_fst.div_const 2)).prodMk (contDiff_snd.comp contDiff_snd)
  have hright : ContDiff ℝ ∞ (fun p : ℝ × Point ↦
      (p.2.1 - κ p.1 - p.1 / 2, p.2.2)) :=
    (hs.sub (contDiff_fst.div_const 2)).prodMk (contDiff_snd.comp contDiff_snd)
  have hTu := (Tu d).smooth.comp
    (hleft.contDiffOn (s := Ici N ×ˢ Floer.closedStrip)) (fun p hp ↦ hp.2)
  have hTv := (Tv d).smooth.comp
    (hright.contDiffOn (s := Ici N ×ˢ Floer.closedStrip)) (fun p hp ↦ hp.2)
  exact (hY d).prodMk
    (((mulVecCLM _).contDiff.comp_contDiffOn hTu).prodMk
      (((mulVecCLM _).contDiff.comp_contDiffOn hTv).prodMk
        (contDiff_spliceCutoff_strip.comp hs).contDiffOn))

/-- The same normalized matrix is jointly smooth on the entire original
neck ray and closed strip. No matrix continuity hypothesis is supplied. -/
theorem contDiffOn_jointSplicedMatrix {N : ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hY : ∀ d, ContDiffOn ℝ ∞
      (fun p : ℝ × Point ↦ rawPt (stripMap (Y p.1) p.2 d)) (Ici N ×ˢ Floer.closedStrip))
    (hN : ∀ R, N ≤ R → NeckSplice (Y R) a b R (κ R))
    (hG : ∀ R (hR : N ≤ R) d,
      (neckSpliceData (hN R hR) d).Good (Tu d) (Tv d) (c d) (unitOrtho (c d)))
    (ρ : RotationFamily D) (d : D) :
    ContDiffOn ℝ ∞ (jointSplicedMatrix Y κ Tu Tv c ρ d) (Ici N ×ˢ Floer.closedStrip) := by
  have hInput := contDiffOn_jointSpliceInput Y κ Tu Tv c hκ hY d
  have hFrame : ContDiffOn ℝ ∞
      (fun p ↦ spliceFrame (rawPt (c d)) (unitOrtho (c d))
        (jointSpliceInput Y κ Tu Tv c d p)) (Ici N ×ˢ Floer.closedStrip) :=
    (contDiffOn_spliceFrame _ _).comp hInput (fun p hp ↦ by
      rw [← jointSpliceInput_eq Y κ Tu Tv c (hN p.1 hp.1) d p.2]
      exact SpliceData.input_mem_spliceOpen (hG p.1 hp.1 d) _)
  have hm : ContDiff ℝ ∞ (fun p : ℝ × Point ↦ (p.1,((0 : ℝ),(mid : ℝ)))) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const)
  have hMid := hFrame.comp (hm.contDiffOn (s := Ici N ×ˢ Floer.closedStrip))
    (fun p hp ↦ ⟨hp.1,(mid : ChordInterval).property⟩)
  have hTranspose : ContDiff ℝ ∞ (fun A : M₃ ↦ Aᵀ) := by
    convert (transposeCLM.contDiff (n := ∞)) using 1
    funext A
    simp only [transposeCLM_apply]
  exact (((ρ.smooth d).comp (contDiff_snd.comp contDiff_snd)).contDiffOn.mul
    (hFrame.mul (hTranspose.comp_contDiffOn hMid))).mul contDiffOn_const

end JainFirst.Unconditional.ContinuationEquationContinuity

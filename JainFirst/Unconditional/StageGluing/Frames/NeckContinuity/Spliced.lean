module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Packages
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-!
# Package N2: the spliced family with its explicit formulas

`existsSplicedFormulaFamily : ExistsSplicedFormulaFamily G φ` (frozen in `Packages.lean`): from neck
control and two transports of the straightened fixed strips with bounded true jets, for every
prescribed neck `N₀` there is a `PreglueFrameFamily` starting at or after `N₀` whose transport is
literally `Transport.splicedTransport` (with a retained proof `hgood` that the splice is well defined
at every neck of the ray) and whose left alignment is `(endLeft Tu)ᵀ · Π_R`.

The construction is the one of `Transport.splicedPreglueFrames` (`Frames/Transport/Main.lean:74–176`),
run again here because that theorem only exports `Nonempty`: same thresholds
(`eventually_exists_originalConstruction`, the neck control, `Transport.eventually_window` with
`ε' = 1`), plus `eventually_ge_atTop N₀`; same jet constant (`Transport.exists_splicedTransport_jet_bound`);
same choice of the literal preglue `mp R` (unique by N1); the same record fields and proofs. All
lemmas are those of `Frames/Transport/*`; nothing there is edited.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.Frames.Transport
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- **Package N2** (frozen `ExistsSplicedFormulaFamily`, `Packages.lean`): the explicit spliced family
of `Transport.splicedPreglueFrames`, from any prescribed neck `N₀` on, with its formulas retained. -/
theorem existsSplicedFormulaFamily {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExistsSplicedFormulaFamily G φ := by
  intro axes ε F aL P s input middle output u v a hH hNeck Tu Tv Λu Λv hTu hTv N₀
  classical
  obtain ⟨⟨Λ₁, hΛ₁⟩, hClose⟩ := hNeck
  have hWin := fun (ε' : ℝ) (hε' : 0 < ε') ↦ eventually_window G φ P hH hClose Tu Tv hε'
  obtain ⟨C, hC0, hC⟩ := exists_splicedTransport_jet_bound hH Tu Tv hTu hTv
  obtain ⟨start, hstart'⟩ := eventually_atTop.1
    (((eventually_exists_originalConstruction G φ P s input middle output u v).and
      (hΛ₁.and (hWin 1 one_pos))).and (eventually_ge_atTop N₀))
  have hstart := fun (R : ℝ) (hR : start ≤ R) ↦ (hstart' R hR).1
  have hN₀ : N₀ ≤ start := (hstart' start le_rfl).2
  let mp : ℝ → C(ChordInterval × ChordInterval, Dart E → UnitSphere) := fun R ↦
    if h : ∃ m, OriginalConstruction G φ P s input middle output u v R m then h.choose
    else ContinuousMap.const _ (middle.val chordStart)
  have hmp : ∀ R : ℝ, start ≤ R → OriginalConstruction G φ P s input middle output u v R (mp R) := by
    intro R hR
    have hex := (hstart R hR).1
    simp only [mp, dite_eq_left hex]
    exact hex.choose_spec
  have hgood : ∀ (R : ℝ) (hR : start ≤ R), AllGood Tu Tv ((hmp R hR).physical G φ P) :=
    fun R hR d ↦ ((hstart R hR).2.2 d (mp R) (hmp R hR)).1
  let Amax := max Λ₁ (max (2 * Λu) (2 * Λv))
  let W : PreglueFrameFamily u v a Tu Tv := {
    start := start
    bound := 3 + Amax + C * (Amax + 2 * Λu + 2 * Λv + 1)
    map := mp
    construction := hmp
    transport := fun R hR ↦ splicedTransport hH Tu Tv ((hmp R hR).physical G φ P) (hgood R hR)
    leftAlign := fun R d ↦ if hR : start ≤ R then
      (endLeft (Tu.coords d))ᵀ * (spliceDataAt G a ((hmp R hR).physical G φ P) d).align
        (middle.val chordStart d) else 1
    rightAlign := fun R d ↦ if hR : start ≤ R then
      (endRight (Tv.coords d))ᵀ * (spliceDataAt G a ((hmp R hR).physical G φ P) d).align
        (middle.val chordStart d) else 1
    jet_le := fun R hR z hz ↦ hC R (mp R) ((hmp R hR).physical G φ P) (hgood R hR) Λ₁
      ((hstart R hR).2.1 (mp R) (hmp R hR)) z hz
    leftAlign_mem := by
      intro R d hR
      simp only [dite_eq_left hR]
      exact Submonoid.mul_mem _ (transpose_mem_of_mem (endLeft_mem _))
        (spherePairRotationMatrix_mem_specialOrthogonal (rawPt_dotProduct_self _) (hgood R hR d).2)
    rightAlign_eq := by
      intro R d hR
      simp only [dite_eq_left hR]
      change (endRight (Tv.coords d))ᵀ * _ =
        (endRight (Tv.coords d))ᵀ * endLeft (Tu.coords d) * ((endLeft (Tu.coords d))ᵀ * _)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (endLeft (Tu.coords d)),
        mul_transpose_self_of_mem (endLeft_mem _), Matrix.one_mul]
    left_eq := by
      intro R hR d z hz hz1
      simp only [dite_eq_left hR]
      have hq : ((stripParameter z.1 : ChordInterval) : ℝ) ≤ stripParameter (-1) :=
        stripParameter_val_le.2 hz1
      have h := SpliceData.matrixFun_left (S := spliceDataAt G a ((hmp R hR).physical G φ P) d)
        (spliceFixedAt G u v a hH Tu Tv d) (q := (stripParameter z.1, chordParameter z.2)) hq
      change (spliceDataAt G a ((hmp R hR).physical G φ P) d).matrixFun (Tu.coords d) (Tv.coords d)
        (middle.val chordStart d) (orthoVec (middle.val chordStart d))
          (stripParameter z.1, chordParameter z.2) = _
      rw [h]
      simp only [lengthShift_stripParameter]
      rfl
    right_eq := by
      intro R hR d z hz hz1
      simp only [dite_eq_left hR]
      have hq : (stripParameter 1 : ℝ) ≤ ((stripParameter z.1 : ChordInterval) : ℝ) :=
        stripParameter_val_le.2 hz1
      have h := SpliceData.matrixFun_right (S := spliceDataAt G a ((hmp R hR).physical G φ P) d)
        (spliceFixedAt G u v a hH Tu Tv d) (q := (stripParameter z.1, chordParameter z.2)) hq
      change (spliceDataAt G a ((hmp R hR).physical G φ P) d).matrixFun (Tu.coords d) (Tv.coords d)
        (middle.val chordStart d) (orthoVec (middle.val chordStart d))
          (stripParameter z.1, chordParameter z.2) = _
      rw [h]
      simp only [lengthShift_stripParameter, sub_eq_add_neg]
      rfl
    leftAlign_tendsto := by
      intro d
      rw [Metric.tendsto_atTop]
      intro ε₀ hε₀
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hWin (ε₀ / 4) (by positivity))
      refine ⟨max N start, fun R hR ↦ ?_⟩
      have hRs : start ≤ R := (le_max_right _ _).trans hR
      have hRN : N ≤ R := (le_max_left _ _).trans hR
      have hal := ((hN R hRN) d (mp R) (hmp R hRs)).2.1
      simp only [dite_eq_left hRs]
      rw [dist_eq_norm]
      have hsub : (endLeft (Tu.coords d))ᵀ *
          (spliceDataAt G a ((hmp R hRs).physical G φ P) d).align (middle.val chordStart d) -
            ((Tu.coords d).matrix (chordFinish, stripTransportMidpoint))ᵀ =
          (endLeft (Tu.coords d))ᵀ *
            ((spliceDataAt G a ((hmp R hRs).physical G φ P) d).align (middle.val chordStart d) -
              1) := by
        rw [Matrix.mul_sub, Matrix.mul_one]
        rfl
      rw [hsub]
      calc _ ≤ ‖(endLeft (Tu.coords d))ᵀ‖ *
            ‖(spliceDataAt G a ((hmp R hRs).physical G φ P) d).align (middle.val chordStart d) -
              1‖ :=
            norm_mul_le _ _
        _ ≤ 3 * (ε₀ / 4) := mul_le_mul (norm_le_three_of_mem (transpose_mem_of_mem (endLeft_mem _)))
            hal (norm_nonneg _) (by norm_num)
        _ < ε₀ := by linarith
    window_tendsto := by
      intro η hη
      filter_upwards [hWin η hη] with R hR
      intro hR' d z hz hz1
      exact (hR d (mp R) (hmp R hR')).2.2 z hz hz1 }
  exact ⟨W, hN₀, hgood, fun R hR d ↦ rfl, fun R hR d ↦ dite_eq_left hR⟩

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

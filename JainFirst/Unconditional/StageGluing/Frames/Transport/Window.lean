module

public import JainFirst.Unconditional.StageGluing.Frames.Transport.Splice

/-!
# The window: the splice is well defined and close to the identity for long necks

If the neck strip is uniformly close to the straightened middle-chord point `c` on the window
`|s| ≤ 1`, then, for all long necks, the projected blend is not small everywhere (`Good`), the
alignment `Π` is close to the identity, and so is the spliced matrix on the window. The constants
depend only on the fixed data.
-/

@[expose] public noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.Transport

open JainFirst.Floer JainFirst.Floer.V4
open JainFirst.Native.BlockG2 (lengthShift lengthShift_stripParameter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "R³" => Fin 3 → ℝ
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Q" => ChordInterval × ChordInterval
local notation "mid" => stripTransportMidpoint

variable {uu vv : C(Q, UnitSphere)} {Tu : SphereStripTransport uu} {Tv : SphereStripTransport vv}
  {c : UnitSphere} {f : R³}

theorem stripMap_param {X : Type} [TopologicalSpace X] (U : C(Q, X)) (s : ℝ) (t : ChordInterval) :
    stripMap U (s, (t : ℝ)) = U (stripParameter s, t) := by
  simp only [stripMap, chordParameter_val]

/-- **Window control.** -/
theorem exists_window_control (hF : SpliceFixed Tu Tv c f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ R₁ : ℝ, ∀ S : SpliceData uu vv, R₁ ≤ S.R →
      (∀ z ∈ Floer.closedStrip, |z.1| ≤ 1 → dist (stripMap S.U z) c ≤ η) →
      S.Good Tu Tv c f ∧ ‖S.align c - 1‖ ≤ ε ∧
      ∀ z ∈ Floer.closedStrip, |z.1| ≤ 1 →
        ‖S.matrixFun Tu Tv c f (stripParameter z.1, chordParameter z.2) - 1‖ ≤ ε := by
  have hc := rawPt_dotProduct_self c
  let ε₁ := min (ε / 4) 1
  have hε₁ : 0 < ε₁ := lt_min (by positivity) one_pos
  have hε₁le : ε₁ ≤ ε / 4 := min_le_left _ _
  obtain ⟨δ₁, hδ₁, hwin⟩ := exists_splice_window hc hF.f_unit hF.cf hε₁
  obtain ⟨δ₂, hδ₂, hpair⟩ := exists_pairRotation_near hc hε₁
  let Fu : Q → R³ := fun q ↦ Tu.matrix q *ᵥ ((endLeft Tu)ᵀ *ᵥ f)
  let Fv : Q → R³ := fun q ↦ Tv.matrix q *ᵥ ((endRight Tv)ᵀ *ᵥ f)
  have hFu : UniformContinuous Fu := CompactSpace.uniformContinuous_of_continuous
    (Tu.matrix.continuous.matrix_mulVec continuous_const)
  have hFv : UniformContinuous Fv := CompactSpace.uniformContinuous_of_continuous
    (Tv.matrix.continuous.matrix_mulVec continuous_const)
  obtain ⟨θu, hθu, hu⟩ := Metric.uniformContinuous_iff.1 hFu δ₁ hδ₁
  obtain ⟨θv, hθv, hv⟩ := Metric.uniformContinuous_iff.1 hFv δ₁ hδ₁
  have hFu_end (t : ChordInterval) : Fu (chordFinish, t) = f := by
    change Tu.matrix (chordFinish, t) *ᵥ ((endLeft Tu)ᵀ *ᵥ f) = f
    rw [endLeft_finish hF t, Matrix.mulVec_mulVec, mul_transpose_self_of_mem (endLeft_mem Tu),
      Matrix.one_mulVec]
  have hFv_end (t : ChordInterval) : Fv (chordStart, t) = f := by
    change Tv.matrix (chordStart, t) *ᵥ ((endRight Tv)ᵀ *ᵥ f) = f
    rw [endRight_start hF t, Matrix.mulVec_mulVec, mul_transpose_self_of_mem (endRight_mem Tv),
      Matrix.one_mulVec]
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1
    (stripParameter_tendsto_atTop.eventually (ball_mem_nhds chordFinish hθu))
  obtain ⟨S₁, hS₁⟩ := eventually_atBot.1
    (stripParameter_tendsto_atBot.eventually (ball_mem_nhds chordStart hθv))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max (S₀ + 1) (1 - S₁), fun S hR hclose ↦ ?_⟩
  have hR₀ : S₀ + 1 ≤ S.R := (le_max_left _ _).trans hR
  have hR₁ : 1 - S₁ ≤ S.R := (le_max_right _ _).trans hR
  -- the window estimate at one point
  have hpoint : ∀ (s : ℝ) (t : ChordInterval), |s| ≤ 1 →
      1 / 4 ≤ spliceBlend (S.input Tu Tv f (stripParameter s, t)) ⬝ᵥ
          spliceBlend (S.input Tu Tv f (stripParameter s, t)) ∧
        ‖spliceFrame (rawPt c) f (S.input Tu Tv f (stripParameter s, t)) - 1‖ ≤ ε₁ := by
    intro s t hs
    have hs' := abs_le.1 hs
    have hU : dist (S.U (stripParameter s, t)) c ≤ min δ₁ δ₂ := by
      rw [← stripMap_param]
      exact hclose (s, (t : ℝ)) t.property hs
    refine hwin _ ?_ ?_ ?_ (spliceCutoff_mem _)
    · exact (norm_rawPt_sub_le _ _).trans (hU.trans (min_le_left _ _))
    · change ‖Fu (lengthShift S.R (stripParameter s), t) - f‖ ≤ δ₁
      rw [lengthShift_stripParameter, ← hFu_end t, ← dist_eq_norm]
      refine (hu ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hS₀ _ (by linarith)
    · change ‖Fv (lengthShift (-S.R) (stripParameter s), t) - f‖ ≤ δ₁
      rw [lengthShift_stripParameter, ← hFv_end t, ← dist_eq_norm]
      refine (hv ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hS₁ _ (by linarith)
  -- the neck centre
  have hmid : dist (S.U (mid, mid)) c ≤ min δ₁ δ₂ := by
    have h := hclose ((0 : ℝ), ((stripTransportMidpoint : ChordInterval) : ℝ))
      stripTransportMidpoint.property (by simp)
    rwa [stripMap_param, stripParameter_zero] at h
  obtain ⟨hden, halign⟩ := hpair _ ((norm_rawPt_sub_le _ _).trans (hmid.trans (min_le_right _ _)))
  have hgood : S.Good Tu Tv c f := by
    refine ⟨fun q ↦ ?_, hden⟩
    rcases chordInterval_window_cases q.1 with h | h | ⟨s, hs, hq⟩
    · rw [S.blend_left hF h]; norm_num
    · rw [S.blend_right hF h]; norm_num
    · have hq' : q = (stripParameter s, q.2) := Prod.ext hq rfl
      rw [hq']
      exact (hpoint s q.2 hs).1
  have hAmem : S.align c ∈ SO₃ :=
    spherePairRotationMatrix_mem_specialOrthogonal (rawPt_dotProduct_self _) hden
  refine ⟨hgood, halign.trans (hε₁le.trans (by linarith)), fun z hz hz1 ↦ ?_⟩
  have hF1 := (hpoint z.1 (chordParameter z.2) hz1).2
  have hA := norm_le_three_of_mem hAmem
  have hid : spliceFrame (rawPt c) f (S.input Tu Tv f (stripParameter z.1, chordParameter z.2)) *
      S.align c - 1 = (spliceFrame (rawPt c) f
        (S.input Tu Tv f (stripParameter z.1, chordParameter z.2)) - 1) * S.align c +
          (S.align c - 1) := by
    rw [sub_mul, one_mul]; abel
  change ‖spliceFrame (rawPt c) f (S.input Tu Tv f (stripParameter z.1, chordParameter z.2)) *
      S.align c - 1‖ ≤ ε
  rw [hid]
  calc _ ≤ ‖(spliceFrame (rawPt c) f
        (S.input Tu Tv f (stripParameter z.1, chordParameter z.2)) - 1) * S.align c‖ +
          ‖S.align c - 1‖ := norm_add_le _ _
    _ ≤ ε₁ * 3 + ε₁ := add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul hF1 hA (norm_nonneg _) hε₁.le)) halign
    _ ≤ ε := by linarith

end JainFirst.Unconditional.StageGluing.Frames.Transport

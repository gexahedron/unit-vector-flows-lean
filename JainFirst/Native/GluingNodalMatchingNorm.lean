module

public import JainFirst.Native.GluingNodalMatching
import all JainFirst.Native.GluingNodalMatching
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Quantitative inverse on the native node-matching source

The source is literally
`(nodeDifference ev ev').ker` from `nodalPair_regular`.

The first component is the disc. Its supplied lift `K` takes values in the
kernel of that same disc equation operator `D`; it right-inverts the same
marked evaluation `ev`. The second component may be the stationary strip.
No lift from the stationary kernel is presumed.

This is the triangular-correction idea underlying Schur elimination, specialized
to the native matching source. No proof is copied from PaperLib; its full
complement/invertible-block formalism is unnecessary here. The norm estimate
is new support for the minimal-disc uniform-inverse action. Bounds uniform over
actual discs and marked points, and the geometric neck splice, remain inputs.
-/

@[expose] public noncomputable section

namespace JainFirst.Native.Gluing

variable {E F E' F' P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Correct the supplied broken inverse inside the kernel of the same disc
operator, so that its values obey the literal node constraint. The estimate
retains the supplied component inverses and same-disc evaluation lift.

In `DiscEndpointChart`, take `E = slice.ker`,
`D = (fderiv ℝ f 0).comp slice.ker.subtypeL` and `ev = fderiv ℝ eval 0`.
The endpoint's kernel-evaluation surjectivity supplies a bounded lift `K`
when the brane model is finite-dimensional; it does not supply a uniform bound.
-/
theorem nodalPair_rightInverse_norm
    (D : E →L[ℝ] F) (D' : E' →L[ℝ] F')
    (ev : E →L[ℝ] P) (ev' : E' →L[ℝ] P)
    (Q : F →L[ℝ] E) (Q' : F' →L[ℝ] E') (K : P →L[ℝ] D.ker)
    (hQ : D.comp Q = ContinuousLinearMap.id ℝ F)
    (hQ' : D'.comp Q' = ContinuousLinearMap.id ℝ F')
    (hK : (ev.domRestrict D.ker).comp K = ContinuousLinearMap.id ℝ P) :
    ∃ R : (F × F') →L[ℝ] (nodeDifference ev ev').ker,
      ((D.prodMap D').domRestrict (nodeDifference ev ev').ker).comp R =
        ContinuousLinearMap.id ℝ (F × F') ∧
      ‖R‖ ≤ (1 + ‖K‖ * (‖ev‖ + ‖ev'‖)) * max ‖Q‖ ‖Q'‖ := by
  let Δ := (nodeDifference ev ev').comp (Q.prodMap Q')
  let S : (F × F') →L[ℝ] (E × E') :=
    ((Q.comp (ContinuousLinearMap.fst ℝ F F')) -
      D.ker.subtypeL.comp (K.comp Δ)).prod
        (Q'.comp (ContinuousLinearMap.snd ℝ F F'))
  have hS (y : F × F') : S y ∈ (nodeDifference ev ev').ker := by
    change ev (Q y.1 - (K (ev (Q y.1) - ev' (Q' y.2)) : E)) - ev' (Q' y.2) = 0
    have hKy : ev (K (ev (Q y.1) - ev' (Q' y.2)) : E) =
        ev (Q y.1) - ev' (Q' y.2) :=
      DFunLike.congr_fun hK (ev (Q y.1) - ev' (Q' y.2))
    rw [map_sub, hKy]
    abel
  let R : (F × F') →L[ℝ] (nodeDifference ev ev').ker :=
    S.codRestrict _ hS
  refine ⟨R, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    apply Prod.ext
    · change D (Q y.1 - (K (ev (Q y.1) - ev' (Q' y.2)) : E)) = y.1
      have hDK : D (K (ev (Q y.1) - ev' (Q' y.2)) : E) = 0 :=
        (K (ev (Q y.1) - ev' (Q' y.2))).property
      rw [map_sub, hDK, sub_zero]
      exact DFunLike.congr_fun hQ y.1
    · change D' (Q' y.2) = y.2
      exact DFunLike.congr_fun hQ' y.2
  · refine R.opNorm_le_bound (by positivity) ?_
    intro y
    let c := max ‖Q‖ ‖Q'‖
    have hc : 0 ≤ c := le_trans (norm_nonneg Q) (le_max_left _ _)
    have hy₁ : ‖y.1‖ ≤ ‖y‖ := by
      simpa only [Prod.norm_def] using le_max_left ‖y.1‖ ‖y.2‖
    have hy₂ : ‖y.2‖ ≤ ‖y‖ := by
      simpa only [Prod.norm_def] using le_max_right ‖y.1‖ ‖y.2‖
    have hx : ‖Q y.1‖ ≤ c * ‖y‖ := (Q.le_opNorm y.1).trans (by
      exact mul_le_mul (le_max_left _ _) hy₁ (norm_nonneg _) hc)
    have hx' : ‖Q' y.2‖ ≤ c * ‖y‖ := (Q'.le_opNorm y.2).trans (by
      exact mul_le_mul (le_max_right _ _) hy₂ (norm_nonneg _) hc)
    have hd : ‖ev (Q y.1) - ev' (Q' y.2)‖ ≤
        (‖ev‖ + ‖ev'‖) * (c * ‖y‖) := by
      calc
        ‖ev (Q y.1) - ev' (Q' y.2)‖ ≤ ‖ev (Q y.1)‖ + ‖ev' (Q' y.2)‖ :=
          norm_sub_le _ _
        _ ≤ ‖ev‖ * ‖Q y.1‖ + ‖ev'‖ * ‖Q' y.2‖ :=
          add_le_add (ev.le_opNorm _) (ev'.le_opNorm _)
        _ ≤ ‖ev‖ * (c * ‖y‖) + ‖ev'‖ * (c * ‖y‖) := by gcongr
        _ = _ := by ring
    change max ‖Q y.1 - (K (ev (Q y.1) - ev' (Q' y.2)) : E)‖ ‖Q' y.2‖ ≤
      ((1 + ‖K‖ * (‖ev‖ + ‖ev'‖)) * c) * ‖y‖
    apply max_le
    · calc
        ‖Q y.1 - (K (ev (Q y.1) - ev' (Q' y.2)) : E)‖ ≤
            ‖Q y.1‖ + ‖K (ev (Q y.1) - ev' (Q' y.2))‖ := norm_sub_le _ _
        _ ≤ ‖Q y.1‖ + ‖K‖ * ‖ev (Q y.1) - ev' (Q' y.2)‖ :=
          add_le_add le_rfl (K.le_opNorm _)
        _ ≤ c * ‖y‖ + ‖K‖ * ((‖ev‖ + ‖ev'‖) * (c * ‖y‖)) := by gcongr
        _ = _ := by ring
    · refine hx'.trans ?_
      have hfactor : 1 ≤ 1 + ‖K‖ * (‖ev‖ + ‖ev'‖) :=
        le_add_of_nonneg_right (mul_nonneg (norm_nonneg K)
          (add_nonneg (norm_nonneg ev) (norm_nonneg ev')))
      calc
        c * ‖y‖ = (1 * c) * ‖y‖ := by ring
        _ ≤ ((1 + ‖K‖ * (‖ev‖ + ‖ev'‖)) * c) * ‖y‖ := by gcongr

open Filter
open scoped Topology

variable {Eg Fg : Type*}
  [NormedAddCommGroup Eg] [NormedSpace ℝ Eg]
  [NormedAddCommGroup Fg] [NormedSpace ℝ Fg] [CompleteSpace Fg]

/-- The native node-matched inverse feeds the existing quantitative splice
theorem. The source of `patch` is the actual matching kernel, and the broken
operator in the commutator is its restriction to that same kernel. -/
theorem eventually_exists_uniform_rightInverse_of_nodal_splice
    (D : E →L[ℝ] F) (D' : E' →L[ℝ] F')
    (ev : E →L[ℝ] P) (ev' : E' →L[ℝ] P)
    (Q : F →L[ℝ] E) (Q' : F' →L[ℝ] E') (K : P →L[ℝ] D.ker)
    (hQ : D.comp Q = ContinuousLinearMap.id ℝ F)
    (hQ' : D'.comp Q' = ContinuousLinearMap.id ℝ F')
    (hK : (ev.domRestrict D.ker).comp K = ContinuousLinearMap.id ℝ P)
    (T : ℝ → Eg →L[ℝ] Fg)
    (cut : ℝ → Fg →L[ℝ] (F × F'))
    (patch : ℝ → (nodeDifference ev ev').ker →L[ℝ] Eg)
    (merge : ℝ → (F × F') →L[ℝ] Fg) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcut : ∀ᶠ t in atTop, ‖cut t‖ ≤ B)
    (hpatch : ∀ᶠ t in atTop, ‖patch t‖ ≤ A)
    (hpartition : ∀ᶠ t in atTop,
      (merge t).comp (cut t) = ContinuousLinearMap.id ℝ Fg)
    (herror : Tendsto (fun t ↦ ‖(T t).comp (patch t) - (merge t).comp
      ((D.prodMap D').domRestrict (nodeDifference ev ev').ker)‖) atTop (𝓝 0)) :
    ∃ R : (F × F') →L[ℝ] (nodeDifference ev ev').ker,
      ((D.prodMap D').domRestrict (nodeDifference ev ev').ker).comp R =
        ContinuousLinearMap.id ℝ (F × F') ∧
      ‖R‖ ≤ (1 + ‖K‖ * (‖ev‖ + ‖ev'‖)) * max ‖Q‖ ‖Q'‖ ∧
      ∀ᶠ t in atTop, ∃ S : Fg →L[ℝ] Eg,
        (T t).comp S = ContinuousLinearMap.id ℝ Fg ∧
        ‖S‖ ≤ 2 * (A * ((1 + ‖K‖ * (‖ev‖ + ‖ev'‖)) * max ‖Q‖ ‖Q'‖) * B) := by
  obtain ⟨R, hR, hRnorm⟩ := nodalPair_rightInverse_norm D D' ev ev' Q Q' K hQ hQ' hK
  refine ⟨R, hR, hRnorm, ?_⟩
  have hsplice := StripGluing.eventually_exists_uniform_rightInverse_of_splice
    T ((D.prodMap D').domRestrict (nodeDifference ev ev').ker)
    R cut patch merge hA hR hcut hpatch hpartition herror
  filter_upwards [hsplice] with t ht
  obtain ⟨S, hS, hSnorm⟩ := ht
  refine ⟨S, hS, hSnorm.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRnorm hA) hB)
    (by norm_num)

end JainFirst.Native.Gluing

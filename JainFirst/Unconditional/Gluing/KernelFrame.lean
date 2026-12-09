module

public import JainFirst.Unconditional.Gluing.SliceCoverage

/-!
# Gate 4, coverage input (K1): a kernel frame dual to the slice, from approximate kernel vectors

`sliceRightInverse_spec` needs a frame `e : G → W` of `ker D` with `ℓ e = 1`. It is obtained from
approximate kernel vectors `k : G → W` (for gluing: cut-off translation vectors `β ∂ₛu(· + R)`,
`β ∂ₛv(· − R)` of the two rigid components) by projecting to `ker D` along `range Q` and
normalizing against the slice:

`kernelFrame D Q ℓ k = (1 - Q D) k (ℓ (1 - Q D) k)⁻¹`.

`kernelFrame_spec`: `D e = 0`, `ℓ e = 1`, `‖e‖ ≤ ‖(1 - Q D) k‖ (1 - θ)⁻¹`, whenever
`θ = ‖ℓ (1 - Q D) k - 1‖ < 1`; `norm_kernelFrame_mul_le` bounds the product `‖e‖ ‖ℓ‖` that enters
`‖sliceRightInverse‖ ≤ (1 + ‖e‖ ‖ℓ‖) ‖Q‖`. Only the product needs to be bounded: in the neck-centred
weighted norm `‖k‖ ≈ exp (δ R)` while the unweighted slice pairing has `‖ℓ‖ ≈ exp (-δ R)`.
Abstract Banach-space statements.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.Gluing

set_option autoImplicit false

variable {W Y G : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The kernel projection of the approximate kernel vectors, `(1 - Q D) k`. -/
def kernelProjection (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (k : G →L[ℝ] W) : G →L[ℝ] W :=
  (ContinuousLinearMap.id ℝ W - Q.comp D).comp k

/-- The kernel frame dual to the slice: `(1 - Q D) k (ℓ (1 - Q D) k)⁻¹`. -/
def kernelFrame (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (ℓ : W →L[ℝ] G) (k : G →L[ℝ] W) :
    G →L[ℝ] W :=
  (kernelProjection D Q k).comp (Ring.inverse (ℓ.comp (kernelProjection D Q k)))

/-- **The kernel frame.** If `D Q = 1` and `‖ℓ (1 - Q D) k - 1‖ < 1`, then `e = kernelFrame` maps
into `ker D`, satisfies `ℓ e = 1`, and `‖e‖ ≤ ‖(1 - Q D) k‖ (1 - ‖ℓ (1 - Q D) k - 1‖)⁻¹`. -/
theorem kernelFrame_spec [CompleteSpace G] (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (ℓ : W →L[ℝ] G)
    (k : G →L[ℝ] W) (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hsmall : ‖ℓ.comp (kernelProjection D Q k) - ContinuousLinearMap.id ℝ G‖ < 1) :
    D.comp (kernelFrame D Q ℓ k) = 0 ∧
      ℓ.comp (kernelFrame D Q ℓ k) = ContinuousLinearMap.id ℝ G ∧
      ‖kernelFrame D Q ℓ k‖ ≤ ‖kernelProjection D Q k‖ *
        (1 - ‖ℓ.comp (kernelProjection D Q k) - ContinuousLinearMap.id ℝ G‖)⁻¹ := by
  obtain ⟨-, hright, hnorm⟩ := ring_inverse_comp_spec ℓ (kernelProjection D Q k) hsmall
  have hDP : D.comp (kernelProjection D Q k) = 0 := by
    ext g
    simp only [kernelProjection, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, zero_apply]
    have := DFunLike.congr_fun hDQ (D (k g))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this, sub_self]
  refine ⟨?_, ?_, ?_⟩
  · rw [kernelFrame, ← ContinuousLinearMap.comp_assoc, hDP, ContinuousLinearMap.zero_comp]
  · rw [kernelFrame, ← ContinuousLinearMap.comp_assoc, hright]
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))

/-- The slice defect of the projected approximate kernel is controlled by that of `k` and by the
equation defect `D k`: `‖ℓ (1 - Q D) k - 1‖ ≤ ‖ℓ k - 1‖ + ‖ℓ‖ ‖Q‖ ‖D k‖`. -/
theorem norm_slice_kernelProjection_sub_le (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (ℓ : W →L[ℝ] G)
    (k : G →L[ℝ] W) :
    ‖ℓ.comp (kernelProjection D Q k) - ContinuousLinearMap.id ℝ G‖ ≤
      ‖ℓ.comp k - ContinuousLinearMap.id ℝ G‖ + ‖ℓ‖ * ‖Q‖ * ‖D.comp k‖ := by
  have h : ℓ.comp (kernelProjection D Q k) - ContinuousLinearMap.id ℝ G =
      (ℓ.comp k - ContinuousLinearMap.id ℝ G) - ℓ.comp (Q.comp (D.comp k)) := by
    ext g
    simp only [kernelProjection, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub]
    abel
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  calc ‖ℓ.comp (Q.comp (D.comp k))‖ ≤ ‖ℓ‖ * ‖Q.comp (D.comp k)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖ℓ‖ * (‖Q‖ * ‖D.comp k‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖ℓ‖ * ‖Q‖ * ‖D.comp k‖ := by ring

/-- `‖(1 - Q D) k‖ ≤ ‖k‖ + ‖Q‖ ‖D k‖`. -/
theorem norm_kernelProjection_le (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W) (k : G →L[ℝ] W) :
    ‖kernelProjection D Q k‖ ≤ ‖k‖ + ‖Q‖ * ‖D.comp k‖ := by
  have h : kernelProjection D Q k = k - Q.comp (D.comp k) := by
    ext g
    simp [kernelProjection]
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))

/-- **Uniform bound for the slice right inverse from approximate kernel data.** With
`θ := ‖ℓ k - 1‖ + ‖ℓ‖ ‖Q‖ ‖D k‖ < 1`, the kernel frame `e` satisfies
`‖e‖ ‖ℓ‖ ≤ ‖ℓ‖ (‖k‖ + ‖Q‖ ‖D k‖) (1 - θ)⁻¹`. -/
theorem norm_kernelFrame_mul_le [CompleteSpace G] (D : W →L[ℝ] Y) (Q : Y →L[ℝ] W)
    (ℓ : W →L[ℝ] G) (k : G →L[ℝ] W) (hDQ : D.comp Q = ContinuousLinearMap.id ℝ Y) {θ : ℝ}
    (hθ : ‖ℓ.comp k - ContinuousLinearMap.id ℝ G‖ + ‖ℓ‖ * ‖Q‖ * ‖D.comp k‖ ≤ θ)
    (hθ1 : θ < 1) :
    ‖kernelFrame D Q ℓ k‖ * ‖ℓ‖ ≤ ‖ℓ‖ * (‖k‖ + ‖Q‖ * ‖D.comp k‖) * (1 - θ)⁻¹ := by
  have hle := norm_slice_kernelProjection_sub_le D Q ℓ k
  have hs : ‖ℓ.comp (kernelProjection D Q k) - ContinuousLinearMap.id ℝ G‖ < 1 := by linarith
  obtain ⟨-, -, hnorm⟩ := kernelFrame_spec D Q ℓ k hDQ hs
  have hinv : (1 - ‖ℓ.comp (kernelProjection D Q k) - ContinuousLinearMap.id ℝ G‖)⁻¹ ≤
      (1 - θ)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hP := norm_kernelProjection_le D Q k
  have h1 : ‖kernelFrame D Q ℓ k‖ ≤ (‖k‖ + ‖Q‖ * ‖D.comp k‖) * (1 - θ)⁻¹ :=
    hnorm.trans (mul_le_mul hP hinv (inv_nonneg.2 (by linarith)) (by positivity))
  calc ‖kernelFrame D Q ℓ k‖ * ‖ℓ‖ ≤ (‖k‖ + ‖Q‖ * ‖D.comp k‖) * (1 - θ)⁻¹ * ‖ℓ‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖ℓ‖ * (‖k‖ + ‖Q‖ * ‖D.comp k‖) * (1 - θ)⁻¹ := by ring

end JainFirst.Unconditional.Gluing

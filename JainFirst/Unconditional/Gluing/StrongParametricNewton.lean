module

public import JainFirst.Unconditional.Gluing.ParametricNewton

/-!
# Gate 4, package G4-N (strong form): Newton–Picard corrections for strongly continuous data

`exists_continuous_sliceZero` (ParametricNewton.lean) asks for right inverses `Q p` continuous in
**operator norm**. The right inverses of the actual strip splice are built from longitudinal
translations of fixed local inverses (`nativeStripTranslateLp`, `translateStripSource`); raw
translations of `Lᵖ` are continuous only **strongly** (for each vector), not in operator norm
(an assembled operator may still be norm-continuous through cancellations, but proving that is
not needed). This file removes the operator-norm hypothesis:

* `continuous_apply_of_strong`: a uniformly bounded, strongly continuous operator family applied
  to a continuous vector family is continuous;
* `exists_continuous_sliceZero_of_strong`: the continuous family of slice zeros, with `Q`
  only strongly continuous and uniformly bounded;
* `continuous_neumannRightInverse_apply`, `norm_neumannRightInverse_le`: the Neumann right
  inverse `S (D S)⁻¹` is strongly continuous and uniformly bounded when `D`, `S` are strongly
  continuous and uniformly bounded with `‖D S - 1‖ ≤ θ < 1` uniformly (resolvent identity);
* `exists_continuous_sliceZero_of_splice`: the combination used by gluing, with the slice
  `range (S (D S)⁻¹) ⊆ range S` of the spliced approximate inverse itself.

Because the source spaces of the actual splices (`StripW1p δ (chordSplicedPlanes … R) 4`) are
different closed subspaces of one ambient space, the abstract statements are for a fixed ambient
`E`; a solution automatically lies in every closed subspace containing `range (S p)`.
These are abstract Banach-space statements (intermediate results for package 1).
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.StripGluing

set_option autoImplicit false

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A uniformly bounded, strongly continuous family of operators applied to a continuous family of
vectors is continuous. -/
theorem continuous_apply_of_strong {P : Type*} [TopologicalSpace P] {Q : P → F →L[ℝ] E} {B : ℝ}
    (hQ : ∀ p, ‖Q p‖ ≤ B) (hQc : ∀ y, Continuous fun p ↦ Q p y) {g : P → F}
    (hg : Continuous g) : Continuous fun p ↦ Q p (g p) := by
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p ↦ B * ‖g p - g q‖) (𝓝 q) (𝓝 0) := by
    have h := hg.tendsto q
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    simpa only [mul_zero] using h.const_mul B
  have h2 : Tendsto (fun p ↦ ‖Q p (g q) - Q q (g q)‖) (𝓝 q) (𝓝 0) := by
    have h := (hQc (g q)).tendsto q
    rwa [tendsto_iff_norm_sub_tendsto_zero] at h
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (by simpa only [add_zero] using h1.add h2)
  have hsplit : Q p (g p) - Q q (g q) = Q p (g p - g q) + (Q p (g q) - Q q (g q)) := by
    rw [map_sub]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add ((Q p).le_of_opNorm_le (hQ p) _) le_rfl)

/-- **Continuity of Newton–Picard corrections for strongly continuous right inverses.** As
`exists_continuous_sliceZero`, with the right inverses `Q p` only strongly continuous (and
uniformly bounded, which the contraction needs anyway). -/
theorem exists_continuous_sliceZero_of_strong [CompleteSpace E] {P : Type*} [TopologicalSpace P]
    (f : P → E → F) (D : P → E →L[ℝ] F) (Q : P → F →L[ℝ] E) {B C r : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hDQ : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ F) (hQ : ∀ p, ‖Q p‖ ≤ B)
    (hquadratic : ∀ p, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖remainder (f p) (D p) x - remainder (f p) (D p) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * B * C * r ≤ 1) (hdefect : ∀ p, B * ‖f p 0‖ ≤ r / 2)
    (hfc : ∀ x ∈ closedBall (0 : E) r, Continuous fun p ↦ f p x)
    (hDc : ∀ x, Continuous fun p ↦ D p x) (hQc : ∀ y, Continuous fun p ↦ Q p y) :
    ∃ sol : P → E, Continuous sol ∧ ∀ p, sol p ∈ closedBall (0 : E) r ∧ sol p ∈ (Q p).range ∧
      f p (sol p) = 0 ∧ ‖sol p‖ ≤ 2 * B * ‖f p 0‖ ∧
      ∀ y ∈ closedBall (0 : E) r, y ∈ (Q p).range → f p y = 0 → y = sol p := by
  choose sol hball hslice hzero hnorm huniq _ using fun p ↦
    exists_unique_zero_in_slice (f p) (D p) (Q p) hB hC hr (hDQ p) (hQ p) (hquadratic p)
      hsmall (hdefect p)
  refine ⟨sol, ?_, fun p ↦ ⟨hball p, hslice p, hzero p, hnorm p, huniq p⟩⟩
  have hfix : ∀ p, picardMap (f p) (D p) (Q p) (sol p) = sol p := fun p ↦
    picardMap_eq_self_of_zero (hDQ p) (hslice p) (hzero p)
  have hest : ∀ p q, ‖sol p - sol q‖ ≤
      2 * ‖picardMap (f p) (D p) (Q p) (sol q) - picardMap (f q) (D q) (Q q) (sol q)‖ := by
    intro p q
    have h1 := norm_picardMap_sub_le hB hC (hQ p) hsmall (hquadratic p) (hball p) (hball q)
    have hsplit : sol p - sol q =
        (picardMap (f p) (D p) (Q p) (sol p) - picardMap (f p) (D p) (Q p) (sol q)) +
        (picardMap (f p) (D p) (Q p) (sol q) - picardMap (f q) (D q) (Q q) (sol q)) := by
      rw [hfix p, hfix q]
      abel
    have h2 := norm_add_le
      (picardMap (f p) (D p) (Q p) (sol p) - picardMap (f p) (D p) (Q p) (sol q))
      (picardMap (f p) (D p) (Q p) (sol q) - picardMap (f q) (D q) (Q q) (sol q))
    rw [← hsplit] at h2
    linarith
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  have hT : Continuous fun p ↦ picardMap (f p) (D p) (Q p) (sol q) := by
    simp only [picardMap_eq]
    exact (continuous_apply_of_strong hQ hQc ((hfc _ (hball q)).sub (hDc _))).neg
  have hlim : Tendsto (fun p ↦ 2 * ‖picardMap (f p) (D p) (Q p) (sol q) -
      picardMap (f q) (D q) (Q q) (sol q)‖) (𝓝 q) (𝓝 0) := by
    have h := hT.tendsto q
    rw [tendsto_iff_norm_sub_tendsto_zero] at h
    simpa using h.const_mul 2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ hest p q) hlim

/-! ### Strong continuity of the Neumann right inverse -/

/-- When `‖D S - 1‖ < 1`, `(D S)⁻¹` is a two-sided inverse of `D S` with the Neumann bound. -/
theorem ring_inverse_comp_spec [CompleteSpace F] (D : E →L[ℝ] F) (S : F →L[ℝ] E)
    (h : ‖D.comp S - ContinuousLinearMap.id ℝ F‖ < 1) :
    (Ring.inverse (D.comp S)).comp (D.comp S) = ContinuousLinearMap.id ℝ F ∧
      (D.comp S).comp (Ring.inverse (D.comp S)) = ContinuousLinearMap.id ℝ F ∧
      ‖Ring.inverse (D.comp S)‖ ≤ (1 - ‖D.comp S - ContinuousLinearMap.id ℝ F‖)⁻¹ := by
  set t : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - D.comp S
  have ht : ‖t‖ < 1 := by rwa [norm_sub_rev]
  set U := Units.oneSub t ht
  have hU : (U : F →L[ℝ] F) = D.comp S := by
    rw [Units.val_oneSub, ContinuousLinearMap.one_def, sub_sub_cancel]
  have hinvU : Ring.inverse (D.comp S) = ((U⁻¹ : (F →L[ℝ] F)ˣ) : F →L[ℝ] F) := by
    rw [← hU, Ring.inverse_unit]
  refine ⟨?_, ?_, ?_⟩
  · rw [hinvU, ← hU, ← ContinuousLinearMap.mul_def, Units.inv_mul,
      ContinuousLinearMap.one_def]
  · rw [hinvU, ← hU, ← ContinuousLinearMap.mul_def, Units.mul_inv,
      ContinuousLinearMap.one_def]
  · rw [norm_sub_rev]
    change ‖Ring.inverse (D.comp S)‖ ≤ (1 - ‖t‖)⁻¹
    rw [← hU, Units.val_oneSub]
    have hinv : ‖Ring.inverse (1 - t)‖ ≤ ‖(1 : F →L[ℝ] F)‖ - 1 + (1 - ‖t‖)⁻¹ := by
      rw [NormedRing.inverse_one_sub t ht]
      exact tsum_geometric_le_of_norm_lt_one t ht
    have h1 : ‖(1 : F →L[ℝ] F)‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le
    linarith

/-- Uniform bound for the Neumann right inverse. -/
theorem norm_neumannRightInverse_le [CompleteSpace F] (D : E →L[ℝ] F) (S : F →L[ℝ] E)
    {b θ : ℝ} (hS : ‖S‖ ≤ b) (hθ : θ < 1)
    (hsmall : ‖D.comp S - ContinuousLinearMap.id ℝ F‖ ≤ θ) :
    ‖neumannRightInverse D S‖ ≤ b * (1 - θ)⁻¹ := by
  have h := (neumannRightInverse_spec D S (hsmall.trans_lt hθ)).2
  have hpos : 0 < 1 - ‖D.comp S - ContinuousLinearMap.id ℝ F‖ := by linarith
  have hinv : (1 - ‖D.comp S - ContinuousLinearMap.id ℝ F‖)⁻¹ ≤ (1 - θ)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  refine h.trans ?_
  have hb : 0 ≤ b := (norm_nonneg _).trans hS
  exact mul_le_mul hS hinv (inv_nonneg.2 hpos.le) hb

/-- **Strong continuity of the Neumann right inverse.** If `D p`, `S p` are strongly continuous
and uniformly bounded and `‖D p S p - 1‖ ≤ θ < 1` uniformly, then `p ↦ S p (D p S p)⁻¹ y` is
continuous for every `y`. The proof is the resolvent identity
`T p - T q = T p (D q S q - D p S p) T q` for `T = (D S)⁻¹`. -/
theorem continuous_neumannRightInverse_apply [CompleteSpace F] {P : Type*} [TopologicalSpace P]
    {D : P → E →L[ℝ] F} {S : P → F →L[ℝ] E} {a b θ : ℝ}
    (hD : ∀ p, ‖D p‖ ≤ a) (hS : ∀ p, ‖S p‖ ≤ b) (hθ : θ < 1)
    (hsmall : ∀ p, ‖(D p).comp (S p) - ContinuousLinearMap.id ℝ F‖ ≤ θ)
    (hDc : ∀ x, Continuous fun p ↦ D p x) (hSc : ∀ y, Continuous fun p ↦ S p y) (y : F) :
    Continuous fun p ↦ neumannRightInverse (D p) (S p) y := by
  have hspec := fun p ↦ ring_inverse_comp_spec (D p) (S p) ((hsmall p).trans_lt hθ)
  have hTb : ∀ p, ‖Ring.inverse ((D p).comp (S p))‖ ≤ (1 - θ)⁻¹ := by
    intro p
    have hpos : 0 < 1 - ‖(D p).comp (S p) - ContinuousLinearMap.id ℝ F‖ := by
      linarith [hsmall p]
    exact (hspec p).2.2.trans (inv_anti₀ (by linarith) (by linarith [hsmall p]))
  -- `p ↦ D p (S p z)` is continuous for every `z`.
  have hDS : ∀ z, Continuous fun p ↦ D p (S p z) := fun z ↦
    continuous_apply_of_strong hD hDc (hSc z)
  have hTc : Continuous fun p ↦ Ring.inverse ((D p).comp (S p)) y := by
    refine continuous_iff_continuousAt.2 fun q ↦ ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨z, hz⟩ : ∃ z, z = Ring.inverse ((D q).comp (S q)) y := ⟨_, rfl⟩
    have hres : ∀ p, Ring.inverse ((D p).comp (S p)) y - Ring.inverse ((D q).comp (S q)) y =
        Ring.inverse ((D p).comp (S p)) (D q (S q z) - D p (S p z)) := by
      intro p
      have h1 : Ring.inverse ((D p).comp (S p)) (D p (S p z)) = z := by
        have := DFunLike.congr_fun (hspec p).1 z
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
      have h2 : D q (S q z) = y := by
        have := DFunLike.congr_fun (hspec q).2.1 y
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← hz]
          using this
      rw [map_sub, h1, h2, hz]
    have hlim : Tendsto (fun p ↦ (1 - θ)⁻¹ * ‖D p (S p z) - D q (S q z)‖) (𝓝 q) (𝓝 0) := by
      have h := (hDS z).tendsto q
      rw [tendsto_iff_norm_sub_tendsto_zero] at h
      simpa only [mul_zero] using h.const_mul (1 - θ)⁻¹
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hlim
    rw [hres p, ← norm_neg (D p (S p z) - D q (S q z)), neg_sub]
    exact (Ring.inverse ((D p).comp (S p))).le_of_opNorm_le (hTb p) _
  exact continuous_apply_of_strong hS hSc hTc

/-- **Parametric Newton–Picard for a strongly continuous splice.** From strongly continuous,
uniformly bounded linearizations `D p` and approximate right inverses `S p` with
`‖D p S p - 1‖ ≤ 1/2`, a uniform quadratic estimate, a uniformly small defect and equations
pointwise continuous in the parameter: a continuous family of zeros, each unique in its slice
`range (S (D S)⁻¹)` and ball, and lying in `range (S p)`. -/
theorem exists_continuous_sliceZero_of_splice [CompleteSpace E] [CompleteSpace F]
    {P : Type*} [TopologicalSpace P]
    (f : P → E → F) (D : P → E →L[ℝ] F) (S : P → F →L[ℝ] E) {a b C r : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hD : ∀ p, ‖D p‖ ≤ a) (hS : ∀ p, ‖S p‖ ≤ b)
    (hsplice : ∀ p, ‖(D p).comp (S p) - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 2)
    (hquadratic : ∀ p, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖remainder (f p) (D p) x - remainder (f p) (D p) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 8 * b * C * r ≤ 1) (hdefect : ∀ p, 2 * b * ‖f p 0‖ ≤ r / 2)
    (hfc : ∀ x ∈ closedBall (0 : E) r, Continuous fun p ↦ f p x)
    (hDc : ∀ x, Continuous fun p ↦ D p x) (hSc : ∀ y, Continuous fun p ↦ S p y) :
    ∃ sol : P → E, Continuous sol ∧ ∀ p, sol p ∈ closedBall (0 : E) r ∧
      sol p ∈ (neumannRightInverse (D p) (S p)).range ∧ sol p ∈ (S p).range ∧
      f p (sol p) = 0 ∧ ‖sol p‖ ≤ 4 * b * ‖f p 0‖ ∧
      ∀ y ∈ closedBall (0 : E) r, y ∈ (neumannRightInverse (D p) (S p)).range →
        f p y = 0 → y = sol p := by
  have hθ : (1 / 2 : ℝ) < 1 := by norm_num
  have hQ : ∀ p, ‖neumannRightInverse (D p) (S p)‖ ≤ 2 * b := by
    intro p
    have h := norm_neumannRightInverse_le (D p) (S p) (hS p) hθ (hsplice p)
    norm_num at h
    linarith
  have hDQ : ∀ p, (D p).comp (neumannRightInverse (D p) (S p)) = ContinuousLinearMap.id ℝ F :=
    fun p ↦ (neumannRightInverse_spec (D p) (S p) ((hsplice p).trans_lt hθ)).1
  have hsmall' : 4 * (2 * b) * C * r ≤ 1 := by
    have h : 4 * (2 * b) * C * r = 8 * b * C * r := by ring
    rw [h]
    exact hsmall
  obtain ⟨sol, hcont, hsol⟩ := exists_continuous_sliceZero_of_strong f D
    (fun p ↦ neumannRightInverse (D p) (S p)) (by linarith : (0 : ℝ) ≤ 2 * b) hC hr hDQ hQ
    hquadratic hsmall' hdefect hfc hDc
    (continuous_neumannRightInverse_apply hD hS hθ hsplice hDc hSc)
  refine ⟨sol, hcont, fun p ↦ ?_⟩
  obtain ⟨hball, hslice, hzero, hnorm, huniq⟩ := hsol p
  have hnorm' : ‖sol p‖ ≤ 4 * b * ‖f p 0‖ := by
    have h : 2 * (2 * b) * ‖f p 0‖ = 4 * b * ‖f p 0‖ := by ring
    rw [← h]
    exact hnorm
  refine ⟨hball, hslice, ?_, hzero, hnorm', huniq⟩
  obtain ⟨η, hη⟩ := LinearMap.mem_range.1 hslice
  exact LinearMap.mem_range.2 ⟨Ring.inverse ((D p).comp (S p)) η, hη⟩

end JainFirst.Unconditional.Gluing

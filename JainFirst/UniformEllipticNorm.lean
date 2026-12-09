module

public import TauCeti.Analysis.Sobolev.Local.Norm
import TauCeti.Analysis.Sobolev.Local.Coordinates
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Topology.Sets.Opens

/-!
# Sobolev norm bookkeeping for uniform elliptic estimates

These proofs backport the additional norm inequalities used by the quantitative CR
estimates in the newer Tau Ceti checkout. The definition of the Sobolev norm is unchanged.
-/

public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {p : ℝ≥0∞} {U V : Set ℂ} {k : ℕ} {f g : ℂ → F}

/-- On a set that agrees almost everywhere with its interior, every weak derivative on the
interior realizes the successor-order norm. This applies to open sets and to the half-discs
`Ω ∩ {0 ≤ im}` (`TauCeti.inter_setOf_im_nonneg_ae_eq_interior`). -/
theorem eLpNormWkp_succ_eq_of_hasWeakFDerivOn_interior
    (hU : U =ᵐ[volume] (Opens.interior U : Set ℂ)) {D : ℂ → ℂ →L[ℝ] F}
    (hD : HasWeakFDerivOn volume (Opens.interior U) f D) :
    eLpNormWkp p U (k + 1) f = eLpNorm f p (volume.restrict U) + eLpNormWkp p U k D := by
  refine le_antisymm (eLpNormWkp_succ_le hD) ?_
  rw [eLpNormWkp_succ]
  gcongr
  refine le_iInf₂ fun D' hD' => (eLpNormWkp_congr_ae ?_).le
  rw [Measure.restrict_congr_set hU]
  exact hD.ae_eq hD'

/-- On an open set, the order-`k` norm of a weak derivative is at most the order-`k + 1` norm of
the function. At `k = 0` this bounds `‖D‖_{Lᵖ(Ω)}` by `‖f‖_{W^{1,p}(Ω)}`. -/
theorem eLpNormWkp_le_eLpNormWkp_succ_of_hasWeakFDerivOn {Ω : Opens ℂ} {D : ℂ → ℂ →L[ℝ] F}
    (hD : HasWeakFDerivOn volume Ω f D) : eLpNormWkp p Ω k D ≤ eLpNormWkp p Ω (k + 1) f := by
  rw [eLpNormWkp_succ_eq_of_hasWeakFDerivOn hD]
  exact le_add_self

/-- On a set that agrees almost everywhere with its interior, for instance a half-disc
`Ω ∩ {0 ≤ im}`, a finite successor-order norm is realized by a weak derivative on the interior of
finite norm of the previous order. -/
theorem exists_hasWeakFDerivOn_interior_eLpNormWkp_succ_eq_of_ne_top
    (hU : U =ᵐ[volume] (Opens.interior U : Set ℂ)) (hf : eLpNormWkp p U (k + 1) f ≠ ∞) :
    ∃ D : ℂ → ℂ →L[ℝ] F, HasWeakFDerivOn volume (Opens.interior U) f D ∧
      eLpNormWkp p U k D ≠ ∞ ∧
      eLpNormWkp p U (k + 1) f = eLpNorm f p (volume.restrict U) + eLpNormWkp p U k D := by
  obtain ⟨D, hD, hDk⟩ := exists_hasWeakFDerivOn_of_eLpNormWkp_succ_ne_top hf
  exact ⟨D, hD, hDk, eLpNormWkp_succ_eq_of_hasWeakFDerivOn_interior hU hD⟩

/-- A local estimate `‖v‖_{Lᵗ(V)} ≤ C ‖v‖_{W^{k,r}(W)}` on every `V` with compact closure in an
open `W` makes every `u ∈ W^{k,r}_loc(Ω, F)` locally `Lᵗ`. -/
theorem MemWkpLoc.memLpLoc_of_forall_exists_eLpNorm_le {Ω : Opens ℂ} {r t : ℝ≥0∞}
    (hf : MemWkpLoc r Ω k f)
    (hest : ∀ {V : Set ℂ} {W : Opens ℂ}, IsCompact (closure V) → closure V ⊆ W →
      ∃ C : ℝ≥0, ∀ v : ℂ → F, eLpNorm v t (volume.restrict V) ≤ C * eLpNormWkp r W k v) :
    MemLpLoc t Ω f := by
  refine memLpLoc_iff.2 fun K hKΩ hK => ?_
  obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  have hKc : closure K = K := hK.isClosed.closure_eq
  obtain ⟨C, hC⟩ := hest (W := W) (by rwa [hKc]) (by rwa [hKc])
  exact memLp_iff.2 ((hC f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top
    (lt_top_iff_ne_top.2 (hf.eLpNormWkp_ne_top_of_closure_subset hWc hWΩ))))

/-- The triangle inequality for the `W^{k,p}` norm over a finite sum. -/
theorem eLpNormWkp_sum_le [CompleteSpace F] {ι : Type*} {s : Finset ι} {u : ι → ℂ → F}
    (hp : 1 ≤ p) : eLpNormWkp p U k (∑ i ∈ s, u i) ≤ ∑ i ∈ s, eLpNormWkp p U k (u i) :=
  Finset.le_sum_of_subadditive (fun u : ℂ → F ↦ eLpNormWkp p U k u) eLpNormWkp_zero_fun.le
    (fun _ _ ↦ eLpNormWkp_add_le hp) s u

/-- A linear isometric equivalence does not increase the `W^{k,p}` size. -/
private theorem eLpNormWkp_linearIsometryEquiv_comp_le [CompleteSpace G] (e : F ≃ₗᵢ[ℝ] G)
    (f : ℂ → F) : eLpNormWkp p U k (fun z => e (f z)) ≤ eLpNormWkp p U k f := by
  have hn : ‖(e.toContinuousLinearEquiv : F →L[ℝ] G)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  have he : ‖(e.toContinuousLinearEquiv : F →L[ℝ] G)‖ₑ ≤ 1 :=
    (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_one.2 hn)
  calc
    _ ≤ ‖(e.toContinuousLinearEquiv : F →L[ℝ] G)‖ₑ * eLpNormWkp p U k f :=
      eLpNormWkp_clm_comp_le (e.toContinuousLinearEquiv : F →L[ℝ] G)
    _ ≤ 1 * eLpNormWkp p U k f := by gcongr
    _ = _ := one_mul _

/-- **Linear isometric equivalences preserve the `W^{k,p}` size.** For a linear isometric
equivalence `e : F ≃ₗᵢ[ℝ] G` between complete spaces, `‖e ∘ f‖_{W^{k,p}(U)} = ‖f‖_{W^{k,p}(U)}`. -/
@[simp]
theorem eLpNormWkp_linearIsometryEquiv_comp [CompleteSpace F] [CompleteSpace G]
    (e : F ≃ₗᵢ[ℝ] G) (f : ℂ → F) :
    eLpNormWkp p U k (fun z => e (f z)) = eLpNormWkp p U k f := by
  refine le_antisymm (eLpNormWkp_linearIsometryEquiv_comp_le e f) ?_
  calc
    _ = eLpNormWkp p U k (fun z => e.symm (e (f z))) := by simp
    _ ≤ _ := eLpNormWkp_linearIsometryEquiv_comp_le e.symm _

/-- A continuous linear map of norm at most one does not increase the `W^{k,p}` norm. -/
theorem eLpNormWkp_clm_comp_le_of_norm_le_one [CompleteSpace G] (A : F →L[ℝ] G) (hA : ‖A‖ ≤ 1) :
    eLpNormWkp p U k (fun z => A (f z)) ≤ eLpNormWkp p U k f :=
  (eLpNormWkp_clm_comp_le A).trans (mul_le_of_le_one_left zero_le (by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 hA))

/-- The `W^{k,p}` norm of a pair of functions is at most the sum of the norms of its
components. -/
theorem eLpNormWkp_prodMk_le [CompleteSpace F] [CompleteSpace G] (hp : 1 ≤ p) {v : ℂ → G} :
    eLpNormWkp p U k (fun z => (f z, v z)) ≤ eLpNormWkp p U k f + eLpNormWkp p U k v := by
  have h : (fun z => (f z, v z)) = (fun z => ContinuousLinearMap.inl ℝ F G (f z)) +
      fun z => ContinuousLinearMap.inr ℝ F G (v z) := by
    ext1 z
    simp
  rw [h]
  exact (eLpNormWkp_add_le hp).trans (add_le_add
    (eLpNormWkp_clm_comp_le_of_norm_le_one _ (ContinuousLinearMap.norm_inl_le_one ℝ F G))
    (eLpNormWkp_clm_comp_le_of_norm_le_one _ (ContinuousLinearMap.norm_inr_le_one ℝ F G)))

/-- Evaluating a field of linear maps at a vector `v` with `‖v‖ ≤ 1` does not increase the
`W^{k,p}` norm. -/
theorem eLpNormWkp_apply_le_of_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace F] (f : ℂ → E →L[ℝ] F) {v : E} (hv : ‖v‖ ≤ 1) :
    eLpNormWkp p U k (fun z => f z v) ≤ eLpNormWkp p U k f :=
  eLpNormWkp_clm_comp_le_of_norm_le_one (ContinuousLinearMap.apply ℝ F v)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => by
      simpa using (A.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg A) hv))

/-- On an open set, a partial derivative `z ↦ D z v`, `‖v‖ ≤ 1`, of a weak derivative `D` of `f`
has `W^{k,p}` norm at most the `W^{k+1,p}` norm of `f`. -/
theorem eLpNormWkp_apply_le_eLpNormWkp_succ_of_hasWeakFDerivOn [CompleteSpace F] {Ω : Opens ℂ}
    {D : ℂ → ℂ →L[ℝ] F} (hD : HasWeakFDerivOn volume Ω f D) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    eLpNormWkp p Ω k (fun z => D z v) ≤ eLpNormWkp p Ω (k + 1) f :=
  (eLpNormWkp_apply_le_of_norm_le_one D hv).trans
    (eLpNormWkp_le_eLpNormWkp_succ_of_hasWeakFDerivOn hD)

/-- On a set `U` almost everywhere equal to its interior, a partial derivative `z ↦ D z v`,
`‖v‖ ≤ 1`, of a weak derivative `D` of `f` on the interior has `W^{k,p}(U)` norm at most the
`W^{k+1,p}(U)` norm of `f`. -/
theorem eLpNormWkp_apply_le_eLpNormWkp_succ_of_hasWeakFDerivOn_interior [CompleteSpace F]
    (hU : U =ᵐ[volume] (Opens.interior U : Set ℂ)) {D : ℂ → ℂ →L[ℝ] F}
    (hD : HasWeakFDerivOn volume (Opens.interior U) f D) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    eLpNormWkp p U k (fun z => D z v) ≤ eLpNormWkp p U (k + 1) f := by
  rw [eLpNormWkp_succ_eq_of_hasWeakFDerivOn_interior hU hD]
  exact (eLpNormWkp_apply_le_of_norm_le_one D hv).trans le_add_self

/-- Negation preserves the `W^{k,p}` norm. -/
@[simp]
theorem eLpNormWkp_neg : eLpNormWkp p U k (-f) = eLpNormWkp p U k f := by
  induction k generalizing F with
  | zero => simpa only [eLpNormWkp_zero] using eLpNorm_neg f p (volume.restrict U)
  | succ k ih =>
    rw [eLpNormWkp_succ, eLpNormWkp_succ, eLpNorm_neg]
    congr 1
    refine le_antisymm (le_iInf₂ fun D hD => iInf₂_le_of_le (-D) hD.neg ?_)
      (le_iInf₂ fun D hD => iInf₂_le_of_le (-D) (by simpa using hD.neg) ?_)
    all_goals exact (ih (f := D)).le

/-- The triangle inequality for the `W^{k,p}` norm of a difference. -/
theorem eLpNormWkp_sub_le (hp : 1 ≤ p) :
    eLpNormWkp p U k (f - g) ≤ eLpNormWkp p U k f + eLpNormWkp p U k g := by
  rw [sub_eq_add_neg]
  exact (eLpNormWkp_add_le hp).trans_eq (by rw [eLpNormWkp_neg])

/-- **A chain bound bounds the `W^{m,p}` norm.** Let `C` be finite and nonzero. If the iterated
weak derivatives of `f` on the interior of `S` are bounded in `Lᵖ(S)` by `C` times those of `g` on
the interior of `T` in `Lᵖ(T)`, in the sense of `TauCeti.WeakDerivChainLe`, then
`‖f‖_{W^{m,p}(S)} ≤ C ‖g‖_{W^{m,p}(T)}`. The
derivatives of `f` must exist, which `MemWkpLoc q S m f` provides for any exponent `q`; those of
`g` need not, the right side being `∞` otherwise. -/
theorem WeakDerivChainLe.eLpNormWkp_le {S T : Set ℂ} {C : ℝ≥0∞} (hC : C ≠ ∞) (hC0 : C ≠ 0)
    {m : ℕ} (h : WeakDerivChainLe p S T C m f g) {q : ℝ≥0∞} (hf : MemWkpLoc q S m f) :
    eLpNormWkp p S m f ≤ C * eLpNormWkp p T m g := by
  induction m generalizing F with
  | zero => simpa using h.eLpNorm_le
  | succ m ih =>
    obtain ⟨-, Df, hDf, hDfm⟩ := memWkpLoc_succ_iff.1 hf
    simpa using le_add_mul_eLpNormWkp_succ_of_forall_hasWeakFDerivOn (a := 0) hC
      (fun h0 => absurd h0 hC0) fun Dg hDg _ => by
        rw [zero_add, mul_add]
        exact (eLpNormWkp_succ_le hDf).trans
          (add_le_add h.eLpNorm_le (ih (h.weakFDeriv hDf hDg) hDfm))

/-- **The `W^{k+1,p}` norm through partial derivatives.** If `D` is a weak derivative of `f` on the
interior of `U`, the `W^{k+1,p}(U)` norm of `f` is at most its `Lᵖ(U)` norm plus the
`W^{k,p}(U)` norms of the partial derivatives `z ↦ D z 1` and `z ↦ D z I`, weighted by the norms
of the maps `L₁`, `L₂` that reassemble `D` from them
(`ContinuousLinearMap.fun_eq_smulRightL_reCLM_add_smulRightL_imCLM`). This is the norm form of
`TauCeti.memWkpLoc_succ_iff_apply_one_apply_I`. -/
theorem eLpNormWkp_succ_le_eLpNorm_add_apply_one_add_apply_I [CompleteSpace F] (hp : 1 ≤ p)
    {D : ℂ → ℂ →L[ℝ] F} (hD : HasWeakFDerivOn volume (Opens.interior U) f D) :
    eLpNormWkp p U (k + 1) f ≤ eLpNorm f p (volume.restrict U) +
      (‖ContinuousLinearMap.smulRightL ℝ ℂ F Complex.reCLM‖ₑ *
          eLpNormWkp p U k (fun z => D z 1) +
        ‖ContinuousLinearMap.smulRightL ℝ ℂ F Complex.imCLM‖ₑ *
          eLpNormWkp p U k (fun z => D z Complex.I)) := by
  refine (eLpNormWkp_succ_le hD).trans ?_
  gcongr
  conv_lhs => rw [ContinuousLinearMap.fun_eq_smulRightL_reCLM_add_smulRightL_imCLM D]
  exact (eLpNormWkp_add_le hp).trans (add_le_add (eLpNormWkp_clm_comp_le _)
    (eLpNormWkp_clm_comp_le _))

end TauCeti

module

public import JainFirst.UniformHigherJetBoundary
public import JainFirst.UniformHigherJetHalfComposition
import all JainFirst.UniformHigherJetNonlinear
import all JainFirst.UniformHigherJetBoundary
import JainFirst.BoundaryBootstrapFreeze
import JainFirst.BoundaryBootstrap

/-!
# Uniform nonlinear estimates up to a totally real boundary

The quantitative composition induction controls the coefficients frozen along a
family of weak solutions. The all-order half-plane linear estimate then gains one
Sobolev derivative, with constants independent of the family index. The initial
weak-gradient bound and compact image bounds are explicit.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V}

/-- The linear half-plane estimate with zero zeroth-order term, on the fixed space
of an isometric involution. The frozen coefficient norm is the only coefficient bound. -/
theorem exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn_halfPlane
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {p : ℝ≥0} (hp : 2 < p) (k : ℕ) {U : Set ℂ}
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (A : ℂ → V →L[ℝ] V) (f u : ℂ → V),
      IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})
        (fun z _ => A z) (fun z _ => f z) u →
      ContinuousOn A ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) →
      (∀ s : ℝ, (s : ℂ) ∈ Ω → R (u s) = u s) →
      (∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (A s v) = -A s (R v)) →
      (∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}), A z * A z = -1) →
      eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (max k 1) A ≤ M →
      MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k f →
      eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (k + 1) u ≤
        C * (eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k f +
          eLpNorm u p (volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let Λ : Submodule ℝ V := LinearMap.eqLocus (R : V →ₗ[ℝ] V) LinearMap.id
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_le_of_isWeakCRSolutionHalf_of_hasWeakFDerivOn
    hR hΩ (Λ := Λ) (fun _ hv => hv) hp
    (ENNReal.inv_add_inv_lt_one_of_two_lt (by exact_mod_cast hp)) le_rfl k hUc hUΩ M
  refine ⟨C, fun A f u h hAc huR hAR hA2 hAM hf => ?_⟩
  have hA1 : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 1 A :=
    (memWkpLoc_of_eLpNormWkp_ne_top
      (ne_top_of_le_ne_top ENNReal.coe_ne_top hAM)).of_le (le_max_right k 1)
  obtain ⟨DA, hDA, hDAp⟩ := hA1.exists_weakFDeriv
  have hΛ : ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v ∈ Λ, ⟪v, A s (u s)⟫_ℝ = 0 := by
    intro s hs v hv
    have hinner := R.inner_map_map v (A s (u s))
    change R v = v at hv
    rw [hv, hAR s hs, huR s hs, inner_neg_right] at hinner
    exact self_eq_neg.1 hinner.symm
  have hsol := h.isWeakCRSolutionHalf (by exact_mod_cast hp.le) (by
    rwa [Opens.interior_inter_setOf_im_nonneg_eq_upperHalf] at hDA)
    hA1.memLpLoc hDAp.memLpLoc (hAc.clm_apply h.continuousOn) hΛ
  exact hC A 0 DA u f hsol hDA hAc hAR hA2 hAM (by simp) hf

private theorem exists_eLpNormWkp_comp_graph_le_halfPlane
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {p : ℝ≥0} (hp : 2 < p) (m : ℕ) {W : Opens ℂ} {W₁ : Set ℂ}
    (hW₁c : IsCompact (closure W₁)) (hW₁W : closure W₁ ⊆ W)
    (L : Set (ℂ × V)) (B : ℝ) (X : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (g : ℂ × V → G) (u : ℂ → V), ContDiff ℝ (m + 1) g →
      ContinuousOn u ((W : Set ℂ) ∩ {z | 0 ≤ z.im}) →
      (∀ z ∈ (W : Set ℂ) ∩ {z | 0 ≤ z.im}, (z, u z) ∈ L) →
      (∀ i ≤ m + 1, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g x‖ ≤ B) →
      1 + eLpNormWkp p ((W : Set ℂ) ∩ {z | 0 ≤ z.im}) (m + 1)
        (fun z => ((z, u z) : ℂ × V)) ≤ X →
      eLpNormWkp p (W₁ ∩ {z | 0 ≤ z.im}) (m + 1) (fun z => g (z, u z)) ≤ C := by
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_comp_le_of_norm_le_halfPlane
    (F := ℂ × V) (G := G) (Ω := W) hp m B.toNNReal hW₁c hW₁W
  refine ⟨C * X ^ (m + 1), fun g u hg hu hL hgB hX =>
    (hC g univ _ isOpen_univ hg.contDiffOn (continuousOn_id.prodMk hu)
      (mapsTo_univ _ _) fun z hz i hi =>
        (hgB i hi _ (hL z hz)).trans (Real.le_coe_toNNReal B)).trans ?_⟩
  push_cast
  gcongr
  exact hX

private theorem exists_eLpNormWkp_add_two_le_halfPlane
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {p : ℝ≥0} (hp : 2 < p) {m : ℕ}
    {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ (m + 1) (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ (m + 1) (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ m + 1, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ m + 1, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n))
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v,
      R (J n s (u n s) v) = -J n s (u n s) (R v))
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (ih : ∀ U : Set ℂ, IsCompact (closure U) → closure U ⊆ Ω →
      ∃ B : ℝ≥0, ∀ n, eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (m + 1) (u n) ≤ B)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ B : ℝ≥0, ∀ n, eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (m + 2) (u n) ≤ B := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨W, hW, hUW, hWΩ, hWc⟩ :=
    exists_mapsTo_conj_between_and_isCompact_closure hUc hΩ hUΩ
  obtain ⟨W₁, hW₁, hUW₁, hW₁W, hW₁c⟩ :=
    exists_mapsTo_conj_between_and_isCompact_closure hUc hW hUW
  have hW₁le : (W₁ : Set ℂ) ⊆ W := subset_closure.trans hW₁W
  have hWle : (W : Set ℂ) ⊆ Ω := subset_closure.trans hWΩ
  have hH (X Y : Set ℂ) (hXY : X ⊆ Y) :
      X ∩ {z | 0 ≤ z.im} ⊆ Y ∩ {z | 0 ≤ z.im} := inter_subset_inter_left _ hXY
  obtain ⟨B, hB⟩ := ih W hWc hWΩ
  have hWpc : IsCompact (closure ((W : Set ℂ) ∩ {z | 0 ≤ z.im})) :=
    hWc.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
  obtain ⟨K', hK', hK'u⟩ := hK _ (hH _ _ hWΩ)
    (hWc.inter_right (isClosed_le continuous_const continuous_im))
  obtain ⟨BJ, hBJ⟩ := hBJ _ (hWc.prod hK')
  obtain ⟨Bη, hBη⟩ := hBη _ (hWc.prod hK')
  obtain ⟨X, hX⟩ := exists_eLpNormWkp_graph_le
    (by exact_mod_cast (one_lt_two.trans hp).le) (m + 1) hWpc hB
  have hgB (n : ℕ) (z : ℂ) (hz : z ∈ (W : Set ℂ) ∩ {z | 0 ≤ z.im}) :
      (z, u n z) ∈ closure (W : Set ℂ) ×ˢ K' :=
    ⟨subset_closure hz.1, hK'u n ⟨subset_closure hz.1, hz.2⟩⟩
  obtain ⟨CJ, hCJ⟩ := exists_eLpNormWkp_comp_graph_le_halfPlane
    (V := V) (G := V →L[ℝ] V) hp m hW₁c hW₁W _ BJ X
  obtain ⟨Cη, hCη⟩ := exists_eLpNormWkp_comp_graph_le_halfPlane
    (V := V) (G := V) hp m hW₁c hW₁W _ Bη X
  let M : ℝ≥0 := CJ + Cη
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn_halfPlane
    hR hW₁ hp (m + 1) hUc hUW₁ M
  refine ⟨C * (M + B), fun n => ?_⟩
  have huW := (hu n).continuousOn.mono (hH _ _ hWle)
  have hA : eLpNormWkp p ((W₁ : Set ℂ) ∩ {z | 0 ≤ z.im}) (m + 1)
      (fun z => J n z (u n z)) ≤ M :=
    (hCJ _ _ (hJ n) huW (hgB n) (hBJ n) (hX n)).trans (by simp [M])
  have hf : eLpNormWkp p ((W₁ : Set ℂ) ∩ {z | 0 ≤ z.im}) (m + 1)
      (fun z => η n z (u n z)) ≤ M :=
    (hCη _ _ (hη n) huW (hgB n) (hBη n) (hX n)).trans (by simp [M])
  have hsub := hH _ _ (hW₁le.trans hWle)
  have hsol : IsWeakCauchyRiemannOn p ((W₁ : Set ℂ) ∩ {z | 0 ≤ z.im})
      (fun z _ => J n z (u n z)) (fun z _ => η n z (u n z)) (u n) :=
    (isWeakCauchyRiemannOn_congr_ae (J' := fun z _ => J n z (u n z))
      (η' := fun z _ => η n z (u n z)) (.of_forall fun _ => rfl)
      (.of_forall fun _ => rfl)).1 ((hu n).mono hsub)
  refine (hC _ _ _ hsol ((hJ n).continuous.comp_continuousOn
    (continuousOn_id.prodMk ((hu n).continuousOn.mono hsub)))
    (fun s hs => huR n s ((hW₁le.trans hWle) hs))
    (fun s hs => hJR n s ((hW₁le.trans hWle) hs))
    (ae_mono (Measure.restrict_mono hsub le_rfl) (hJ2 n))
    (by rwa [max_eq_left (by omega)])
    (memWkpLoc_of_eLpNormWkp_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hf))).trans ?_
  push_cast
  gcongr
  exact eLpNorm_le_eLpNormWkp.trans ((eLpNormWkp_mono_set (hH _ _ hW₁le)).trans (hB n))

/-- Uniform nonlinear Sobolev estimates of every finite order on upper-half windows.
The common involution encodes the totally real boundary condition. Bounds for all
frozen coefficients are proved from the coefficient jets and the preceding solution norm. -/
theorem exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_halfPlane
    (hR : Function.Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) {ℓ : ℕ}
    {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (J n) (η n) (u n))
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v,
      R (J n s (u n s) v) = -J n s (u n s) (R v))
    (hK : ∀ K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, IsCompact K →
      ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ B : ℝ≥0, ∀ n, ∃ D,
        HasWeakFDerivOn volume (Opens.interior ((W : Set ℂ) ∩ {z | 0 ≤ z.im})) (u n) D ∧
          eLpNorm D p (volume.restrict ((W : Set ℂ) ∩ {z | 0 ≤ z.im})) ≤ B)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ B : ℝ≥0, ∀ n, eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (ℓ + 1) (u n) ≤ B := by
  lift p to ℝ≥0 using hp'
  have hp2 : 2 < p := by exact_mod_cast hp
  suffices ∀ m ≤ ℓ, ∀ U : Set ℂ, IsCompact (closure U) → closure U ⊆ Ω →
      ∃ B : ℝ≥0, ∀ n, eLpNormWkp p (U ∩ {z | 0 ≤ z.im}) (m + 1) (u n) ≤ B from
    this ℓ le_rfl U hUc hUΩ
  intro m hm
  induction m with
  | zero =>
    intro U hUc hUΩ
    obtain ⟨W, hUW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hUc hUΩ
    obtain ⟨K', hK', hK'u⟩ := hK _ (inter_subset_inter_left _ hWΩ)
      (hWc.inter_right (isClosed_le continuous_const continuous_im))
    obtain ⟨r, hr⟩ := hK'.isBounded.exists_norm_le
    obtain ⟨B, hB⟩ := hd W hWc hWΩ
    obtain ⟨B₀, hB₀⟩ := exists_eLpNorm_le_of_ae_norm_le (E := V) (p := p)
      ((measure_mono inter_subset_left).trans_lt
        ((measure_mono subset_closure).trans_lt hWc.measure_lt_top)).ne r
    refine ⟨B₀ + B, fun n => ?_⟩
    obtain ⟨D, hD, hDB⟩ := hB n
    refine (eLpNormWkp_mono_set (inter_subset_inter_left _
      (subset_closure.trans hUW))).trans ((eLpNormWkp_succ_le (k := 0) hD).trans ?_)
    rw [eLpNormWkp_zero, ENNReal.coe_add]
    refine add_le_add (hB₀ _ ?_ ?_) hDB
    · exact ((hu n).continuousOn.mono (inter_subset_inter_left _
        (subset_closure.trans hWΩ))).aestronglyMeasurable
          (W.isOpen.measurableSet.inter (measurableSet_le measurable_const measurable_im))
    · exact (ae_restrict_mem (W.isOpen.measurableSet.inter
        (measurableSet_le measurable_const measurable_im))).mono
          fun z hz => hr _ (hK'u n ⟨subset_closure hz.1, hz.2⟩)
  | succ m ih =>
    have hmℓ : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hm
    intro U hUc hUΩ
    exact exists_eLpNormWkp_add_two_le_halfPlane hR hΩ hp2
      (fun n => by exact_mod_cast (hJ n).of_le hmℓ)
      (fun n => by exact_mod_cast (hη n).of_le hmℓ)
      (fun L hL => (hBJ L hL).imp fun B hB n i hi => hB n i (by omega))
      (fun L hL => (hBη L hL).imp fun B hB n i hi => hB n i (by omega))
      hJ2 hu huR hJR hK (ih (by omega)) hUc hUΩ

end TauCeti

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Coordinates for Lagrangian boundary estimates

A smooth Lagrangian embedding is totally real for a smooth tame almost complex structure.
Its adapted coordinates can be centered and equipped with the Euclidean product metric.
The pushed-forward structure is standard along the entire real plane in the chart, as
required for the Neumann condition in the half-disc mean-value inequality.
-/

public noncomputable section

open Set Filter Manifold Metric Module TauCeti
open scoped ContDiff Manifold Topology InnerProductSpace

namespace JainFirst

private abbrev RealCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Real and imaginary coordinates on complex Euclidean space, with the Euclidean product norm. -/
abbrev BoundaryCoordinates (n : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))

private abbrev prodCoordinates (n : ℕ) :
    BoundaryCoordinates n ≃L[ℝ] RealCoordinates n × RealCoordinates n :=
  WithLp.prodContinuousLinearEquiv 2 ℝ _ _

/-- The real subspace of the Euclidean model for the boundary. -/
def boundaryPlane (n : ℕ) : Submodule ℝ (BoundaryCoordinates n) :=
  ((ContinuousLinearMap.snd ℝ (RealCoordinates n) (RealCoordinates n)).comp
    (prodCoordinates n).toContinuousLinearMap).ker

/-- Membership in the real plane is the vanishing of the imaginary coordinate. -/
theorem mem_boundaryPlane {n : ℕ} {v : BoundaryCoordinates n} :
    v ∈ boundaryPlane n ↔ v.ofLp.2 = 0 := Iff.rfl

private def productComplex (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (F × F) →L[ℝ] (F × F) :=
  (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F)

/-- Multiplication by the imaginary unit in real and imaginary coordinates. -/
def boundaryStandardComplex (n : ℕ) : BoundaryCoordinates n →L[ℝ] BoundaryCoordinates n :=
  (prodCoordinates n).symm.toContinuousLinearMap.comp
    ((productComplex (RealCoordinates n)).comp (prodCoordinates n).toContinuousLinearMap)


/-- The standard complex structure sends real and imaginary components to `(-y, x)`. -/
theorem boundaryStandardComplex_ofLp {n : ℕ} (z : BoundaryCoordinates n) :
    (boundaryStandardComplex n z).ofLp = (-z.ofLp.2, z.ofLp.1) := by
  change (prodCoordinates n) ((prodCoordinates n).symm
    (productComplex (RealCoordinates n) (prodCoordinates n z))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The image of the real plane under the standard structure is orthogonal to the real plane. -/
theorem inner_boundaryStandardComplex {n : ℕ} {v w : BoundaryCoordinates n}
    (hv : v ∈ boundaryPlane n) (hw : w ∈ boundaryPlane n) :
    ⟪v, boundaryStandardComplex n w⟫_ℝ = 0 := by
  rw [mem_boundaryPlane] at hv hw
  rw [WithLp.prod_inner_apply]
  change ⟪v.ofLp.1, -w.ofLp.2⟫_ℝ + ⟪v.ofLp.2, w.ofLp.1⟫_ℝ = 0
  rw [hv, hw]
  simp

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Around every point of a smooth Lagrangian embedding there are centered smooth Euclidean
coordinates taking its image to the real plane. The pushed-forward tame structure is smooth
and is multiplication by the imaginary unit at every point on the real plane in the chart. -/
theorem exists_lagrangianBoundaryChart {form : SmoothTwoForm I M}
    (hω : form.IsNondegenerate) {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {i : N → M} (hL : hω.IsLagrangianEmbedding I' i) (p : N) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (finrank ℝ F))
        M (BoundaryCoordinates (finrank ℝ F)) ∞,
      i p ∈ ψ.source ∧ ψ (i p) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i) (boundaryPlane (finrank ℝ F)) ∧
      ContDiffOn ℝ ∞ (J.chartPushforward ψ.toOpenPartialHomeomorph) ψ.target ∧
      ∀ z ∈ ψ.target ∩ (boundaryPlane (finrank ℝ F) : Set _),
        J.chartPushforward ψ.toOpenPartialHomeomorph z = boundaryStandardComplex (finrank ℝ F) := by
  let : Nonempty N := ⟨p⟩
  have hTR : IsTotallyRealEmbedding I' I ∞ (J.toContMDiff ⊤).almostComplexStructureAt i :=
    hL.isTotallyRealEmbedding_of_tames fun x v hv ↦ by
      simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply] using
        (SmoothTwoForm.tames_iff.mp hJ) (i x) v hv
  obtain ⟨χ, -, -, -, -, hp, -, hχ⟩ :=
    hTR.exists_adaptedChart (by simp) (by simp) p
  let φ : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞ :=
    { χ with contMDiffOn_toFun := hχ.contMDiffOn, contMDiffOn_invFun := hχ.contMDiffOn_symm }
  let n := finrank ℝ F
  let b : F ≃L[ℝ] RealCoordinates n :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [n, finrank_euclideanSpace])
  let A : (F × F) ≃L[ℝ] BoundaryCoordinates n :=
    (b.prodCongr b).trans (prodCoordinates n).symm
  let T := (Diffeomorph.smulAdd ∞ (1 : ℝ) (-χ (i p)) one_ne_zero).trans
    (A.toContDiffDiffeomorph ∞)
  have hT (v : F × F) : T v = A (v - χ (i p)) := by
    simp [T, Diffeomorph.coe_trans, sub_eq_add_neg]
  have hTd (v : F × F) : mfderiv 𝓘(ℝ, F × F) 𝓘(ℝ, BoundaryCoordinates n) T v =
      A.toContinuousLinearMap := by
    have he : (T : F × F → BoundaryCoordinates n) =
        fun x ↦ A.toContinuousLinearMap x - A (χ (i p)) :=
      funext fun x ↦ (hT x).trans (map_sub A x _)
    have hd := (A.toContinuousLinearMap.hasFDerivAt.sub_const (A (χ (i p)))).fderiv (x := v)
    rw [mfderiv_eq_fderiv, he, hd]
    ext w
    rfl
  have hA (v : F × F) : A (productComplex F v) = boundaryStandardComplex n (A v) := by
    apply (prodCoordinates n).injective
    simp [A, boundaryStandardComplex, productComplex]
  have hp₂ : (χ (i p)).2 = 0 := (hχ.isImage hp).2 (mem_range_self p)
  let τ : PartialDiffeomorph 𝓘(ℝ, F × F) 𝓘(ℝ, BoundaryCoordinates n)
      (F × F) (BoundaryCoordinates n) ∞ :=
    { toPartialEquiv := T.toHomeomorph.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := T.contMDiff.contMDiffOn
      contMDiffOn_invFun := T.symm.contMDiff.contMDiffOn }
  let ψ := φ.trans τ
  have hτs : τ.source = univ := rfl
  have hs {x : M} : x ∈ ψ.source ↔ x ∈ χ.source := by
    rw [PartialDiffeomorph.trans_source, hτs, preimage_univ, inter_univ]
  have heq : (ψ : M → BoundaryCoordinates n) = T ∘ χ := by
    rw [PartialDiffeomorph.coe_trans]
    rfl
  have hImage : ψ.toOpenPartialHomeomorph.IsImage (range i) (boundaryPlane n) := by
    intro x hx
    change ψ x ∈ boundaryPlane n ↔ x ∈ range i
    rw [mem_boundaryPlane, heq]
    change (T (χ x)).ofLp.2 = 0 ↔ x ∈ range i
    rw [hT]
    change b ((χ x).2 - (χ (i p)).2) = 0 ↔ x ∈ range i
    rw [hp₂, sub_zero, b.map_eq_zero_iff]
    exact hχ.isImage (hs.mp hx)
  refine ⟨ψ, hs.mpr hp, by simp [heq, hT], hImage,
    J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn, ?_⟩
  rintro z ⟨hz, hzL⟩
  let x := ψ.symm z
  have hx : x ∈ ψ.source := ψ.map_target hz
  have hxL : x ∈ range i := (hImage.symm hz).mpr hzL
  have hχd : MDifferentiableAt I 𝓘(ℝ, F × F) χ x := φ.mdifferentiableAt (by simp) (hs.mp hx)
  have hD : mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ x =
      A.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, F × F) χ x) := by
    rw [heq, mfderiv_comp x (T.mdifferentiable (by simp) (χ x)) hχd, hTd]
    rfl
  have hχJ := hχ.mfderiv_comp_toEndomorphism x ⟨hs.mp hx, hxL⟩
  ext v
  rw [← J.toContMDiff_chartPushforward ⊤,
    ContMDiffAlmostComplexStructure.chartPushforward_apply,
    SmoothAlmostComplexStructure.toContMDiff_apply]
  change mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ x
      (J x (mfderiv 𝓘(ℝ, BoundaryCoordinates n) I ψ.symm z v)) = _
  let w := mfderiv 𝓘(ℝ, BoundaryCoordinates n) I ψ.symm z v
  have hw : mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ x w = v :=
    ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hz v
  change mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ x (J x w) = boundaryStandardComplex n v
  rw [← hw, hD]
  change A (mfderiv I 𝓘(ℝ, F × F) χ x (J x w)) =
    boundaryStandardComplex n (A (mfderiv I 𝓘(ℝ, F × F) χ x w))
  rw [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] at hχJ
  have hχJw := DFunLike.congr_fun hχJ w
  change (mfderiv I 𝓘(ℝ, F × F) χ x (J x w) : F × F) =
    productComplex F (mfderiv I 𝓘(ℝ, F × F) χ x w) at hχJw
  exact (congrArg (fun a : F × F ↦ A a) hχJw).trans (hA _)

/-- After dilation to the unit ball, a coordinate field is arbitrarily close to its center value
in every fixed finite derivative order. The original closed ball stays inside the chart domain. -/
theorem exists_pos_rescaled_iteratedFDeriv_sub_le
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Set V} (hU : IsOpen U) (h₀ : 0 ∈ U) {K : V → W} {k : ℕ}
    (hK : ContDiffAt ℝ k K 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, closedBall (0 : V) r ⊆ U ∧
      ∀ a, 0 < a → a ≤ r → ∀ j ≤ k, ∀ z ∈ closedBall (0 : V) 1,
        ‖iteratedFDeriv ℝ j (fun x ↦ K (a • x) - K 0) z‖ ≤ ε := by
  have hsub : ContDiffAt ℝ k (fun z ↦ K z - K 0) 0 := hK.sub contDiffAt_const
  obtain ⟨R, hR, B, hB⟩ := hsub.exists_ball_bound_iteratedFDeriv
  have hnear : ∀ᶠ z in 𝓝 (0 : V), ‖K z - K 0‖ < ε := by
    exact (hsub.continuousAt.norm).eventually (gt_mem_nhds (by simpa using hε))
  have hU' : ∀ᶠ z in 𝓝 (0 : V), z ∈ U := hU.mem_nhds h₀
  obtain ⟨S, hS, hSU⟩ := Metric.eventually_nhds_iff_ball.mp (hU'.and hnear)
  let r := min (min (R / 2) (S / 2)) (min 1 (ε / (max 0 B + 1)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hrS : r < S :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  refine ⟨r, hr, fun z hz ↦ (hSU z ((closedBall_subset_ball hrS) hz)).1, ?_⟩
  intro a ha har j hj z hz
  have hza : ‖a • z‖ ≤ a := by
    simp only [mem_closedBall, dist_zero_right] at hz
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_one] using
      mul_le_mul_of_nonneg_left hz ha.le
  have hzaR : a • z ∈ ball 0 R := by
    simpa only [mem_ball, dist_zero_right] using hza.trans_lt (har.trans_lt hrR)
  have hzaS : a • z ∈ ball 0 S := by
    simpa only [mem_ball, dist_zero_right] using hza.trans_lt (har.trans_lt hrS)
  rcases j with _ | j
  · simpa only [norm_iteratedFDeriv_zero] using (hSU _ hzaS).2.le
  have ha₁ : a ≤ 1 := har.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haε : a ≤ ε / (max 0 B + 1) :=
    har.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpow : a ^ (j + 1) ≤ a := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ ha.le ha₁ (n := j)) ha.le
  rw [TauCeti.norm_iteratedFDeriv_comp_const_smul
    (fun y ↦ K y - K 0), Real.norm_eq_abs, abs_of_pos ha]
  calc a ^ (j + 1) * ‖iteratedFDeriv ℝ (j + 1) (fun y ↦ K y - K 0) (a • z)‖
      ≤ a ^ (j + 1) * (max 0 B + 1) :=
        mul_le_mul_of_nonneg_left
          ((hB _ hj _ hzaR).trans ((le_max_right 0 B).trans (by linarith))) (by positivity)
    _ ≤ a * (max 0 B + 1) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ ≤ ε := (le_div_iff₀ (by positivity)).mp haε

/-- A compact Lagrangian has a finite adapted cover, with uniform bounds through any prescribed
finite derivative order on the closed coordinate balls. The open balls in those same charts
cover the Lagrangian. -/
theorem exists_finite_lagrangianBoundaryCharts [CompactSpace N] {form : SmoothTwoForm I M}
    (hω : form.IsNondegenerate) {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {i : N → M} (hL : hω.IsLagrangianEmbedding I' i) (k : ℕ) :
    ∃ (t : Finset N) (ψ : N → PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (finrank ℝ F))
        M (BoundaryCoordinates (finrank ℝ F)) ∞) (r : N → ℝ) (C : ℝ), 0 ≤ C ∧
      range i ⊆ ⋃ p ∈ t, ((ψ p).source ∩ (ψ p) ⁻¹' ball 0 (r p)) ∧
      ∀ p ∈ t, i p ∈ (ψ p).source ∧ ψ p (i p) = 0 ∧ 0 < r p ∧
        closedBall 0 (r p) ⊆ (ψ p).target ∧
        (ψ p).toOpenPartialHomeomorph.IsImage (range i) (boundaryPlane (finrank ℝ F)) ∧
        (∀ z ∈ (ψ p).target ∩ (boundaryPlane (finrank ℝ F) : Set _),
          J.chartPushforward (ψ p).toOpenPartialHomeomorph z =
            boundaryStandardComplex (finrank ℝ F)) ∧
        ∀ j ≤ k, ∀ z ∈ closedBall 0 (r p),
          ‖iteratedFDeriv ℝ j (J.chartPushforward (ψ p).toOpenPartialHomeomorph) z‖ ≤ C := by
  classical
  choose ψ hs h₀ hLψ hJψ hstd using exists_lagrangianBoundaryChart hω hJ hL
  have hex (p : N) : ∃ r > 0, closedBall 0 r ⊆ (ψ p).target := by
    have hp : 0 ∈ (ψ p).target := h₀ p ▸ (ψ p).map_source (hs p)
    obtain ⟨R, hR, hRψ⟩ := Metric.isOpen_iff.mp (ψ p).open_target _ hp
    exact ⟨R / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hRψ⟩
  choose r hr hrψ using hex
  let U (p : N) := (ψ p).source ∩ (ψ p) ⁻¹' ball 0 (r p)
  have hU (p : N) : IsOpen (U p) :=
    (ψ p).contMDiffOn.continuousOn.isOpen_inter_preimage (ψ p).open_source isOpen_ball
  have hcover : range i ⊆ ⋃ p, U p := by
    rintro _ ⟨p, rfl⟩
    refine mem_iUnion.mpr ⟨p, hs p, ?_⟩
    simpa only [mem_preimage, h₀ p] using mem_ball_self (hr p)
  obtain ⟨t, ht⟩ := (isCompact_range hL.isImmersion.contMDiff.continuous).elim_finite_subcover
    U hU hcover
  have hex (p : N) : ∃ C, 0 ≤ C ∧ ∀ j ≤ k, ∀ z ∈ closedBall 0 (r p),
      ‖iteratedFDeriv ℝ j (J.chartPushforward (ψ p).toOpenPartialHomeomorph) z‖ ≤ C :=
    ((hJψ p).of_le (m := k) (by simp)).exists_nonneg_bound_iteratedFDeriv_of_isOpen
      (ψ p).open_target (isCompact_closedBall _ _) (hrψ p)
  choose C hC hbound using hex
  refine ⟨t, ψ, r, ∑ p ∈ t, C p, Finset.sum_nonneg (fun p _ ↦ hC p), ht,
    fun p hp ↦ ⟨hs p, h₀ p, hr p, hrψ p, hLψ p, hstd p, fun j hj z hz ↦ ?_⟩⟩
  exact (hbound p j hj z hz).trans (Finset.single_le_sum (fun q _ ↦ hC q) hp)

end JainFirst

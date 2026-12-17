module

public import JainFirst.Pairwise.CobordismFixedBoundaryEndCoordinates
public import JainFirst.Pairwise.HamiltonianImageContinuationData
public import JainFirst.NativeInterface.V2.Ends
public import JainFirst.StripEndscDarboux
public import JainFirst.Native.GluingConstantStrip
import all JainFirst.Pairwise.CobordismFixedBoundaryEndEnergy
import all JainFirst.Floer.StripDomain
import all JainFirst.StripEnergyClass
import all JainFirst.StripEndsc
import all JainFirst.StripEndEnergy
import all JainFirst.NativeInterface.V2.Ends

/-!
# Common zero-Hamiltonian end decay rates before any strip or parameter

Packages the Darboux chart, compact target neighborhood, uniform coercivity and spectral gap
exponent for any transverse zero-Hamiltonian intersection `(A, j₀, j₁, p, q, out)` — on both
compact manifolds (`Dart E → UnitSphere`) and noncompact manifolds
(`CobordismFixedBoundaryAmbient`).

Two constructors are provided:

1. `exists_zeroHEndRateWitness`: for any fixed zero-Hamiltonian datum `A` (such as
   `originalFinalData` or `actualSharedData`), chooses `ψ, K, c, C, γ` and `rate = (c * γ) / 2`
   strictly before any strip or continuation perturbation `b`.
2. `exists_zeroHEndRateWitness_of_roundChord`: when the chart `ψ`, subspace `P₁`, and gap `γ > 0`
   are chosen once from a fixed reference structure `J_ref` (such as `potentialProductStructure`
   for `OrdinaryStageFamily` at both `s ≠ ∅` and the base stage `s = ∅`), any zero-Hamiltonian
   datum `A` agreeing with `J_ref` at `(t, j₀ p)` for all `t ∈ [0, 1]` receives a witness with
   `c = 1/2` and **`rate = γ / 4` independent of `A`, `(F, aL)` and `P`**.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold

namespace JainFirst.Unconditional.ContinuationWeight

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Width" => Icc (0 : ℝ) 1

section WitnessStructure

variable {E H M N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Quantitative Darboux chart and common decay-rate witness for a zero-Hamiltonian transverse
intersection `(A, j₀, j₁, p, q)` of Lagrangian dimension `n` at end direction `out`
(`false` = `atTop`, `true` = `atBot`). All geometric data are chosen before any strip or
continuation perturbation `b`. -/
structure ZeroHEndRateWitness (n : ℕ) (A : StripData form) (j₀ : N₀ → M) (j₁ : N₁ → M)
    (out : Bool) (p : N₀) (q : N₁) where
  ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞
  P₁ : Submodule ℝ (BoundaryCoordinates n)
  r : ℝ
  c : ℝ
  Mbound : ℝ
  γ : ℝ
  hx : j₀ p ∈ ψ.source
  hcenter : ψ (j₀ p) = 0
  hr : 0 < r
  hball : ball (0 : BoundaryCoordinates n) r ⊆ ψ.target
  hdisj : Disjoint (boundaryPlane n) P₁
  hP₀ : (stripEndSymplecticForm n).IsIsotropic (boundaryPlane n)
  hP₁ : (stripEndSymplecticForm n).IsIsotropic P₁
  hside₀ : ψ.toOpenPartialHomeomorph.IsImage (range j₀) (boundaryPlane n)
  hside₁ : ψ.toOpenPartialHomeomorph.IsImage (range j₁) P₁
  hψ : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
    form.eval₂ y v w = stripEndSymplecticForm n
      (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y v)
      (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y w)
  hc : 0 < c
  hM : 0 ≤ Mbound
  hco : ∀ z ∈ Width ×ˢ closedBall (0 : BoundaryCoordinates n) (r / 2),
    ∀ w : BoundaryCoordinates n,
      c * ‖w‖ ^ 2 ≤ stripEndSymplecticForm n w
        (cobordismFixedBoundary_endComplex A ψ z w)
  hJbound : ∀ z ∈ Width ×ˢ closedBall (0 : BoundaryCoordinates n) (r / 2),
    ‖cobordismFixedBoundary_endComplex A ψ z‖ ≤ Mbound
  hGap : if out then
      IsStripSpectralGap (boundaryStandardComplex n) P₁ (boundaryPlane n) γ
    else
      IsStripSpectralGap (boundaryStandardComplex n) (boundaryPlane n) P₁ γ

namespace ZeroHEndRateWitness

variable {n : ℕ} {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M} {out : Bool} {p : N₀} {q : N₁}

/-- Energy decay exponent `α = 2 c γ`. -/
def alpha (W : ZeroHEndRateWitness n A j₀ j₁ out p q) : ℝ := 2 * (W.c * W.γ)

/-- Common C¹ and all-order jet decay rate `rate = α / 4 = c γ / 2`. -/
def rate (W : ZeroHEndRateWitness n A j₀ j₁ out p q) : ℝ := W.alpha / 4

/-- Uniform derivative coercivity constant `C = c / (M + 1)^2`. -/
def derivConst (W : ZeroHEndRateWitness n A j₀ j₁ out p q) : ℝ := W.c / (W.Mbound + 1) ^ 2

theorem gamma_pos (W : ZeroHEndRateWitness n A j₀ j₁ out p q) : 0 < W.γ := by
  have h := W.hGap
  cases out
  · exact h.1
  · exact h.1

theorem alpha_pos (W : ZeroHEndRateWitness n A j₀ j₁ out p q) : 0 < W.alpha :=
  mul_pos (by norm_num) (mul_pos W.hc W.gamma_pos)

theorem rate_pos (W : ZeroHEndRateWitness n A j₀ j₁ out p q) : 0 < W.rate :=
  div_pos W.alpha_pos (by norm_num)

theorem derivConst_pos (W : ZeroHEndRateWitness n A j₀ j₁ out p q) : 0 < W.derivConst :=
  div_pos W.hc (pow_pos (by linarith [W.hM]) _)

theorem closedBall_subset_target (W : ZeroHEndRateWitness n A j₀ j₁ out p q) :
    closedBall (0 : BoundaryCoordinates n) (W.r / 2) ⊆ W.ψ.target :=
  (closedBall_subset_ball (half_lt_self W.hr)).trans W.hball

end ZeroHEndRateWitness

end WitnessStructure

section GeneralWitness

variable {E H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M}

/-- Every transverse intersection of a zero-Hamiltonian strip datum (on any compact or noncompact
symplectic manifold) admits a `ZeroHEndRateWitness`. -/
theorem exists_zeroHEndRateWitness (hω : form.IsSymplectic) (A : StripData form)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (out : Bool) {p : N₀} {q : N₁} (hxEq : j₀ p = j₁ q)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)) :
    Nonempty (ZeroHEndRateWitness (finrank ℝ B₀) A j₀ j₁ out p q) := by
  let n := finrank ℝ B₀
  let V := BoundaryCoordinates n
  let σ := stripEndSymplecticForm n
  have hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0) :=
    stripData_freezeSmooth_compatible A 0
  obtain ⟨ψ, P₁, hx, hcenter, hdisj, hP₀, hP₁, hside₀, hside₁, hψ, _⟩ :=
    exists_stripEndDarbouxChart hω hJ₀ hL₀ hL₁ hxEq htrans
  have hzero : (0 : V) ∈ ψ.target := hcenter ▸ ψ.map_source hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hzero)
  let K := closedBall (0 : V) (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKψ : K ⊆ ψ.target := (closedBall_subset_ball (half_lt_self hr)).trans hball
  let J := cobordismFixedBoundary_endComplex A ψ
  have hJ : ContinuousOn J (Width ×ˢ K) :=
    (contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ).continuousOn.mono
      (prod_mono (subset_univ _) hKψ)
  obtain ⟨c, hc, hco⟩ := exists_uniform_tameFamily_coercive σ (isCompact_Icc.prod hK) hJ
    (fun z hz w hw ↦ cobordismFixedBoundary_endComplex_tame (A := A) ψ σ hψ z.1 (hKψ hz.2) w hw)
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc.prod hK).image_of_continuousOn hJ.norm).bddAbove
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hJb : ∀ z ∈ Width ×ˢ K, ‖J z‖ ≤ M := fun z hz ↦
    (hM₀ (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  obtain ⟨gammaPos, hGapPos⟩ := exists_isStripSpectralGap (J₀ := boundaryStandardComplex n)
    norm_boundaryStandardComplex hdisj
  obtain ⟨gammaNeg, hGapNeg⟩ := exists_isStripSpectralGap (J₀ := boundaryStandardComplex n)
    norm_boundaryStandardComplex hdisj.symm
  cases out with
  | false =>
    exact ⟨⟨ψ, P₁, r, c, M, gammaPos, hx, hcenter, hr, hball, hdisj, hP₀, hP₁, hside₀, hside₁,
      hψ, hc, hM, hco, hJb, hGapPos⟩⟩
  | true =>
    exact ⟨⟨ψ, P₁, r, c, M, gammaNeg, hx, hcenter, hr, hball, hdisj, hP₀, hP₁, hside₀, hside₁,
      hψ, hc, hM, hco, hJb, hGapNeg⟩⟩

private theorem endComplex_at_zero_eq_of_pointEq {n : ℕ}
    {A : StripData form} {J_ref : SmoothAlmostComplexStructure I M}
    {ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞}
    {x : M} (hx : x ∈ ψ.source) (hcenter : ψ x = 0)
    (hJ_chart : J_ref.chartPushforward ψ.toOpenPartialHomeomorph 0 = boundaryStandardComplex n)
    {t : ℝ} (hA_eq : A.complexStructure.tangentEndomorphism (t, x) = J_ref.toEndomorphism x) :
    cobordismFixedBoundary_endComplex A ψ (t, 0) = boundaryStandardComplex n := by
  let V := BoundaryCoordinates n
  have hzero : (0 : V) ∈ ψ.target := hcenter ▸ ψ.map_source hx
  rw [← hJ_chart]
  apply ContinuousLinearMap.ext
  intro w
  let y := ψ.symm 0
  have hy_src : y ∈ ψ.source := ψ.map_target hzero
  have hy_eq : y = x := (congrArg ψ.symm hcenter).symm.trans (ψ.left_inv hx)
  have hψy : ψ y = 0 := ψ.right_inv hzero
  let v : TangentSpace I y := mfderiv 𝓘(ℝ, V) I ψ.symm 0 w
  have hmv : (mfderiv I 𝓘(ℝ, V) ψ y v : V) = w :=
    ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hzero w
  have h1 : cobordismFixedBoundary_endComplex A ψ (t, ψ y) (mfderiv I 𝓘(ℝ, V) ψ y v) =
      mfderiv I 𝓘(ℝ, V) ψ y (A.complexStructure.tangentEndomorphism (t, y) v) :=
    cobordismFixedBoundary_endComplex_derivative (A := A) ψ t hy_src v
  have h1' : cobordismFixedBoundary_endComplex A ψ (t, 0) w =
      mfderiv I 𝓘(ℝ, V) ψ y (A.complexStructure.tangentEndomorphism (t, y) v) :=
    (congrArg₂ (fun (q b : V) ↦ cobordismFixedBoundary_endComplex A ψ (t, q) b) hψy hmv).symm.trans h1
  have h2 := (J_ref.toContMDiff ⊤).mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph hy_src
    (ψ.mdifferentiableAt (by simp) hy_src) (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hy_src))
  have h2' := DFunLike.congr_fun h2 v
  simp only [ContinuousLinearMap.comp_apply,
    SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at h2'
  have h2'' : mfderiv I 𝓘(ℝ, V) ψ y (J_ref.toEndomorphism y v) =
      J_ref.chartPushforward ψ.toOpenPartialHomeomorph 0 w :=
    h2'.trans (congrArg₂ (fun (q b : V) ↦ J_ref.chartPushforward ψ.toOpenPartialHomeomorph q b) hψy hmv)
  have hAy : A.complexStructure.tangentEndomorphism (t, y) = J_ref.toEndomorphism y := by
    rw [hy_eq]
    exact hA_eq
  rw [h1', hAy, h2'']

private theorem standardComplex_near_coercive {n : ℕ}
    {B : BoundaryCoordinates n →L[ℝ] BoundaryCoordinates n}
    (hnear : ‖B - boundaryStandardComplex n‖ ≤ 1 / 2)
    (w : BoundaryCoordinates n) :
    (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ stripEndSymplecticForm n w (B w) := by
  let V := BoundaryCoordinates n
  let σ := stripEndSymplecticForm n
  let J₀ := boundaryStandardComplex n
  have hJ₀_sq : J₀ (J₀ w) = -w := by
    apply WithLp.ofLp_injective 2
    simp only [J₀, boundaryStandardComplex_ofLp, WithLp.ofLp_neg]
    exact Prod.ext rfl rfl
  have herror : |σ w ((B - J₀) w)| ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    rw [show σ w ((B - J₀) w) = -⟪w, J₀ ((B - J₀) w)⟫_ℝ from
      stripEndSymplecticForm_eq_neg_inner _ _, abs_neg, ← Real.norm_eq_abs]
    calc
      ‖⟪w, J₀ ((B - J₀) w)⟫_ℝ‖ ≤ ‖w‖ * ‖J₀ ((B - J₀) w)‖ := norm_inner_le_norm _ _
      _ = ‖w‖ * ‖(B - J₀) w‖ := by rw [norm_boundaryStandardComplex]
      _ ≤ ‖w‖ * ((1 / 2 : ℝ) * ‖w‖) := mul_le_mul_of_nonneg_left
        (((B - J₀).le_opNorm w).trans (mul_le_mul_of_nonneg_right hnear (norm_nonneg _)))
        (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by ring
  have hsplit : σ w (B w) = ‖w‖ ^ 2 + σ w ((B - J₀) w) := by
    have hdecomp : B w = J₀ w + (B - J₀) w := by rw [sub_apply, add_sub_cancel]
    change σ.toBilinForm w (B w) = _
    rw [hdecomp, map_add]
    have hg : σ w (J₀ w) = ‖w‖ ^ 2 := by
      rw [show σ w (J₀ w) = -⟪w, J₀ (J₀ w)⟫_ℝ from stripEndSymplecticForm_eq_neg_inner _ _,
        hJ₀_sq, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    change σ.toBilinForm w (J₀ w) = _ at hg
    rw [hg]
  rw [hsplit]
  linarith [(abs_le.mp herror).1]

private theorem exists_nearBall_of_continuousOn {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {J : ℝ × V → V →L[ℝ] V} {T : Set V} (hT : IsOpen T)
    (hzero : (0 : V) ∈ T) (hcont : ContinuousOn J ((univ : Set ℝ) ×ˢ T))
    (J₀ : V →L[ℝ] V) (hEq : ∀ t ∈ Width, J (t, 0) = J₀) :
    ∃ r > (0 : ℝ), ball (0 : V) r ⊆ T ∧
      ∀ z ∈ Width ×ˢ closedBall (0 : V) (r / 2), ‖J z - J₀‖ ≤ 1 / 2 := by
  let O : Set (ℝ × V) := (univ : Set ℝ) ×ˢ T
  have hO : IsOpen O := isOpen_univ.prod hT
  let S_open : Set (ℝ × V) := O ∩ J ⁻¹' Metric.ball J₀ (1 / 2)
  have hOpenSet : IsOpen S_open := hcont.isOpen_inter_preimage hO Metric.isOpen_ball
  have hSub : Width ×ˢ ({0} : Set V) ⊆ S_open := by
    rintro ⟨t, w⟩ ⟨ht, hw⟩
    have hw0 : w = 0 := hw
    subst hw0
    refine ⟨⟨mem_univ _, hzero⟩, ?_⟩
    change dist (J (t, 0)) J₀ < 1 / 2
    rw [dist_eq_norm, hEq t ht, sub_self, norm_zero]
    norm_num
  obtain ⟨U₁, U₂, _, hU₂, hWU₁, h0U₂, hProd⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hOpenSet hSub
  obtain ⟨r, hr, hrU₂⟩ := Metric.mem_nhds_iff.mp (hU₂.mem_nhds (h0U₂ (mem_singleton 0)))
  refine ⟨r, hr, fun w hw ↦ (hProd (show ((0 : ℝ), w) ∈ U₁ ×ˢ U₂ from
      ⟨hWU₁ (show (0 : ℝ) ∈ Width by simp), hrU₂ hw⟩)).1.2,
    fun z hz ↦ ?_⟩
  have hlt : dist (J z) J₀ < 1 / 2 :=
    (hProd (show z ∈ U₁ ×ˢ U₂ from
      ⟨hWU₁ hz.1, hrU₂ (closedBall_subset_ball (half_lt_self hr) hz.2)⟩)).2
  rw [dist_eq_norm] at hlt
  exact hlt.le

/-- Member-independent rate witness from a fixed reference compatible structure `J_ref`:
choose the Darboux chart `ψ`, subspace `P₁`, and spectral gap `γ` ONCE from `(J_ref, j₀, j₁, p, q)`.
Then EVERY zero-Hamiltonian datum `A` whose complex structure agrees with `J_ref` at `(t, j₀ p)`
for all `t ∈ [0, 1]` receives a `ZeroHEndRateWitness` with `c = 1/2` and **`rate = γ / 4`
completely independent of `A`**. -/
theorem exists_roundChord_memberUniform_rateWitness (hω : form.IsSymplectic)
    {J_ref : SmoothAlmostComplexStructure I M} (hJ_ref : form.Compatible J_ref)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (out : Bool) {p : N₀} {q : N₁} (hxEq : j₀ p = j₁ q)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)) :
    ∃ rate₀ > (0 : ℝ), ∀ (A : StripData form),
      (∀ t ∈ Width, A.complexStructure.tangentEndomorphism (t, j₀ p) = J_ref.toEndomorphism (j₀ p)) →
      ∃ W : ZeroHEndRateWitness (finrank ℝ B₀) A j₀ j₁ out p q, W.rate = rate₀ := by
  let n := finrank ℝ B₀
  let J₀ := boundaryStandardComplex n
  obtain ⟨ψ, P₁, hx, hcenter, hdisj, hP₀, hP₁, hside₀, hside₁, hψ, hJ_chart⟩ :=
    exists_stripEndDarbouxChart hω hJ_ref hL₀ hL₁ hxEq htrans
  have hzero : (0 : BoundaryCoordinates n) ∈ ψ.target := hcenter ▸ ψ.map_source hx
  have hJ₀_norm : ‖J₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [one_mul]
    exact (norm_boundaryStandardComplex w).le
  cases out with
  | false =>
    obtain ⟨γ, hGap⟩ := exists_isStripSpectralGap (J₀ := J₀) norm_boundaryStandardComplex hdisj
    refine ⟨(2 * ((1 / 2 : ℝ) * γ)) / 4, by have := hGap.1; positivity, fun A hA_eq ↦ ?_⟩
    obtain ⟨r, hr, hball, hnear⟩ := exists_nearBall_of_continuousOn ψ.open_target hzero
      (contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ).continuousOn J₀
      (fun t ht ↦ endComplex_at_zero_eq_of_pointEq hx hcenter hJ_chart (hA_eq t ht))
    have hJb : ∀ z ∈ Width ×ˢ closedBall (0 : BoundaryCoordinates n) (r / 2),
        ‖cobordismFixedBoundary_endComplex A ψ z‖ ≤ 3 / 2 := fun z hz ↦ by
      have htri : ‖cobordismFixedBoundary_endComplex A ψ z‖ ≤
          ‖cobordismFixedBoundary_endComplex A ψ z - J₀‖ + ‖J₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (cobordismFixedBoundary_endComplex A ψ z - J₀) J₀
      linarith [hnear z hz, hJ₀_norm]
    exact ⟨⟨ψ, P₁, r, 1 / 2, 3 / 2, γ, hx, hcenter, hr, hball, hdisj, hP₀, hP₁, hside₀,
      hside₁, hψ, by norm_num, by norm_num,
      fun z hz w ↦ standardComplex_near_coercive (hnear z hz) w, hJb, hGap⟩, rfl⟩
  | true =>
    obtain ⟨γ, hGap⟩ := exists_isStripSpectralGap (J₀ := J₀) norm_boundaryStandardComplex hdisj.symm
    refine ⟨(2 * ((1 / 2 : ℝ) * γ)) / 4, by have := hGap.1; positivity, fun A hA_eq ↦ ?_⟩
    obtain ⟨r, hr, hball, hnear⟩ := exists_nearBall_of_continuousOn ψ.open_target hzero
      (contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ).continuousOn J₀
      (fun t ht ↦ endComplex_at_zero_eq_of_pointEq hx hcenter hJ_chart (hA_eq t ht))
    have hJb : ∀ z ∈ Width ×ˢ closedBall (0 : BoundaryCoordinates n) (r / 2),
        ‖cobordismFixedBoundary_endComplex A ψ z‖ ≤ 3 / 2 := fun z hz ↦ by
      have htri : ‖cobordismFixedBoundary_endComplex A ψ z‖ ≤
          ‖cobordismFixedBoundary_endComplex A ψ z - J₀‖ + ‖J₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (cobordismFixedBoundary_endComplex A ψ z - J₀) J₀
      linarith [hnear z hz, hJ₀_norm]
    exact ⟨⟨ψ, P₁, r, 1 / 2, 3 / 2, γ, hx, hcenter, hr, hball, hdisj, hP₀, hP₁, hside₀,
      hside₁, hψ, by norm_num, by norm_num,
      fun z hz w ↦ standardComplex_near_coercive (hnear z hz) w, hJb, hGap⟩, rfl⟩

/-- Finite chord carrier of a fixed transverse zero-Hamiltonian pair admits ONE positive rate cap
`ρ > 0` strictly below `W.rate` for every chord `g` and both end directions `out : Bool`. -/
theorem exists_zeroH_pair_rateCap (hω : form.IsSymplectic) (A : StripData form)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    {j₀ : N₀ → M} {j₁ : N₁ → M} {L₀ L₁ : Set M}
    (hL₀ : range j₀ = L₀) (hL₁ : range j₁ = L₁)
    (hnd : NondegeneratePair (I₀ := I₀) (I₁ := I₁) A hω.isNondegenerate j₀ j₁ (fun _ x ↦ x))
    (hFinite : Finite (HamiltonianChord A L₀ L₁)) :
    ∃ ρ > (0 : ℝ), ∀ (g : HamiltonianChord A L₀ L₁) (out : Bool),
      ∃ (p : N₀) (q : N₁) (_ : j₀ p = g.val chordStart) (_ : j₁ q = g.val chordStart)
        (W : ZeroHEndRateWitness (finrank ℝ B₀) A j₀ j₁ out p q), ρ < W.rate := by
  classical
  have hpoint (g : HamiltonianChord A L₀ L₁) :
      ∃ (p : N₀) (q : N₁), j₀ p = g.val chordStart ∧ j₁ q = g.val chordStart := by
    obtain ⟨p, hp⟩ : g.val chordStart ∈ range j₀ := hL₀.symm ▸ g.property.1
    obtain ⟨q, hq⟩ : g.val chordFinish ∈ range j₁ := hL₁.symm ▸ g.property.2.1
    exact ⟨p, q, hp, hq.trans (JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g chordFinish)⟩
  choose p q hp hq using hpoint
  have htrans (g : HamiltonianChord A L₀ L₁) :
      IsCompl (LinearMap.range (mfderiv I₀ I j₀ (p g)).toLinearMap)
        (LinearMap.range (mfderiv I₁ I j₁ (q g)).toLinearMap) := by
    have hmatch : (fun _ : ℝ ↦ fun y : M ↦ y) 1 (j₀ (p g)) = j₁ (q g) := (hp g).trans (hq g).symm
    have hc := hnd.2.2.2 (p g) (q g) hmatch
    change IsCompl ((LinearMap.range (mfderiv I₀ I j₀ (p g)).toLinearMap).map
        (mfderiv I I id (j₀ (p g))).toLinearMap)
      ((LinearMap.range (mfderiv I₁ I j₁ (q g)).toLinearMap).map LinearMap.id) at hc
    rw [mfderiv_id] at hc
    change IsCompl ((LinearMap.range (mfderiv I₀ I j₀ (p g)).toLinearMap).map LinearMap.id)
      ((LinearMap.range (mfderiv I₁ I j₁ (q g)).toLinearMap).map LinearMap.id) at hc
    simpa only [Submodule.map_id] using hc
  have hw (g : HamiltonianChord A L₀ L₁) (out : Bool) :
      Nonempty (ZeroHEndRateWitness (finrank ℝ B₀) A j₀ j₁ out (p g) (q g)) :=
    exists_zeroHEndRateWitness hω A hnd.1 hnd.2.1 out ((hp g).trans (hq g).symm) (htrans g)
  let W (g : HamiltonianChord A L₀ L₁) (out : Bool) := Classical.choice (hw g out)
  let : Fintype (HamiltonianChord A L₀ L₁) := Fintype.ofFinite _
  let Idx := HamiltonianChord A L₀ L₁ × Bool
  by_cases hne : (Finset.univ : Finset Idx).Nonempty
  · let m := Finset.univ.inf' hne (fun z : Idx ↦ (W z.1 z.2).rate)
    have hm : 0 < m := (Finset.lt_inf'_iff hne).2 fun z _ ↦ (W z.1 z.2).rate_pos
    refine ⟨m / 2, half_pos hm, fun g out ↦ ⟨p g, q g, hp g, hq g, W g out, ?_⟩⟩
    exact (half_lt_self hm).trans_le
      (Finset.inf'_le (fun z : Idx ↦ (W z.1 z.2).rate) (Finset.mem_univ (g, out)))
  · exact ⟨1, by norm_num, fun g out ↦ (hne ⟨(g, out), Finset.mem_univ _⟩).elim⟩

end GeneralWitness

end JainFirst.Unconditional.ContinuationWeight

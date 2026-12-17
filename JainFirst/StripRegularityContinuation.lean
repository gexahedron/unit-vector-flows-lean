/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Translation.Kernel
public import TauCeti.MeasureTheory.Function.RankOne
public import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation.VariableStructure
import TauCeti.Analysis.Calculus.ContDiff.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unique continuation for translates of Floer strips

Individual proof backports from Tau Ceti's `MeasureTheory.Function.RankOne`,
`Analysis.Complex.CauchyRiemann.UniqueContinuation.DifferentialInequality`,
`Analysis.Complex.CauchyRiemann.UniqueContinuation.StdComplexLine`,
`Analysis.Calculus.ContDiff.Prod`, and `Geometry.Symplectic.Floer.UniqueContinuation`.
The difference of two solutions obeys a Cauchy--Riemann differential inequality.
A measurable bounded rank-one coefficient reduces it to the pinned linear theorem.
This proves unique continuation on an open strip without boundary assumptions.
-/

public noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Set Topology TauCeti

open scoped NNReal ContDiff

namespace JainFirst.UREG

section Coefficient


variable {𝕜 E F X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace X]
  {μ : Measure X} {x : X → E} {y : X → F}

/-- **A measurable coefficient carrying one vector field to another.** On a finite-dimensional
space `E`, with no inner product assumed, if `y` vanishes wherever `x` does, then there is a
strongly measurable family of linear maps `C t : E → F` with `C t (x t) = y t` and
`‖C t‖ ≤ c ‖y t‖ / ‖x t‖`, for a constant `c` depending only on the norm of `E`. So a pointwise
bound `‖y‖ ≤ M ‖x‖` makes `C` bounded by `c M`. The coefficient is the normalized rank-one
operator for an auxiliary Euclidean structure on `E`. -/
private theorem exists_clm_apply_eq (hy : AEStronglyMeasurable y μ) (hx : AEStronglyMeasurable x μ)
    (h0 : ∀ t, x t = 0 → y t = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ C : X → E →L[𝕜] F, AEStronglyMeasurable C μ ∧
      (∀ t, C t (x t) = y t) ∧ ∀ t, ‖C t‖ ≤ c * (‖y t‖ / ‖x t‖) := by
  -- Transport to a Euclidean model `T : E ≃ ℝⁿ`, where the rank-one operator is available.
  let T : E ≃L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let Tl : E →L[𝕜] EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) := T
  let Ti : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 E)) →L[𝕜] E := T.symm
  refine ⟨‖Tl‖ * ‖Ti‖, by positivity,
    fun t ↦ (TauCeti.rankOneDivNormSq 𝕜 (y t) (T (x t))).comp Tl, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact ((ContinuousLinearMap.compL 𝕜 E _ F).flip Tl).continuous.comp_aestronglyMeasurable
      (hy.rankOneDivNormSq (T.continuous.comp_aestronglyMeasurable hx))
  · by_cases hxt : x t = 0
    · simp [hxt, h0 t hxt]
    · exact TauCeti.rankOneDivNormSq_apply_self _ (by simpa using hxt)
  · by_cases hxt : x t = 0
    · simp [hxt]
    -- `‖x‖ ≤ ‖T⁻¹‖ ‖T x‖` converts the bound `‖y‖ / ‖T x‖` into one in terms of `‖x‖`.
    have hTx : 0 < ‖T (x t)‖ := norm_pos_iff.2 (by simpa using hxt)
    have hxle : ‖x t‖ ≤ ‖Ti‖ * ‖T (x t)‖ := by
      simpa [Ti] using Ti.le_opNorm (T (x t))
    have h1 : ‖y t‖ / ‖T (x t)‖ ≤ ‖Ti‖ * (‖y t‖ / ‖x t‖) := by
      rw [mul_div_assoc', div_le_div_iff₀ hTx (norm_pos_iff.2 hxt)]
      calc ‖y t‖ * ‖x t‖ ≤ ‖y t‖ * (‖Ti‖ * ‖T (x t)‖) := by gcongr
        _ = ‖Ti‖ * ‖y t‖ * ‖T (x t)‖ := by ring
    calc ‖(TauCeti.rankOneDivNormSq 𝕜 (y t) (T (x t))).comp Tl‖
        ≤ ‖TauCeti.rankOneDivNormSq 𝕜 (y t) (T (x t))‖ * ‖Tl‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Ti‖ * (‖y t‖ / ‖x t‖) * ‖Tl‖ := by
          rw [TauCeti.norm_rankOneDivNormSq]
          gcongr
      _ = ‖Tl‖ * ‖Ti‖ * (‖y t‖ / ‖x t‖) := by ring

end Coefficient

section Inequality

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Set ℂ} {J : ℂ → V →L[ℝ] V} {ξ : ℂ → V}

/-- A `C¹` map obeying the differential inequality near its zeros solves a linear Cauchy–Riemann
equation with a measurable, locally bounded coefficient: the regularity the variable-structure
theorems ask for. -/
private theorem exists_coeff_of_norm_le (hΩ : IsOpen Ω) (hJ : ContinuousOn J Ω)
    (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hb : ∀ z ∈ Ω, ξ z = 0 →
      ∃ M, ∀ᶠ w in 𝓝 z, ‖fderiv ℝ ξ w 1 + J w (fderiv ℝ ξ w I)‖ ≤ M * ‖ξ w‖) :
    ∃ C : ℂ → V →L[ℝ] V, AEStronglyMeasurable C (volume.restrict Ω) ∧
      (∀ z ∈ Ω, ∃ M, ∀ᶠ w in 𝓝 z, ‖C w‖ ≤ M) ∧
      ∀ z ∈ Ω, fderiv ℝ ξ z 1 + J z (fderiv ℝ ξ z I) + C z (ξ z) = 0 := by
  -- The Cauchy–Riemann operator of `ξ`, continuous on `Ω`.
  set D : ℂ → V := fun w ↦ fderiv ℝ ξ w 1 + J w (fderiv ℝ ξ w I)
  have hDc : ContinuousOn D Ω := by
    have hdξ := hξ.continuousOn_fderiv_of_isOpen hΩ le_rfl
    exact (hdξ.clm_apply continuousOn_const).add (hJ.clm_apply (hdξ.clm_apply continuousOn_const))
  -- Away from the zeros of `ξ` the inequality holds automatically, since `‖ξ‖` is bounded below.
  replace hb (z) (hz : z ∈ Ω) : ∃ M, ∀ᶠ w in 𝓝 z, ‖D w‖ ≤ M * ‖ξ w‖ := by
    rcases eq_or_ne (ξ z) 0 with h0 | h0
    · exact hb z hz h0
    have hz' := hΩ.mem_nhds hz
    exact isBigO_iff.1 <| (hDc.continuousAt hz').isBigO (F := ℝ) |>.trans
      ((hξ.continuousOn.continuousAt hz').isTheta (F := ℝ) h0).symm.isBigO
  -- At a zero of `ξ` in `Ω` the inequality forces `D = 0`.
  have hD0 (z) (hz : z ∈ Ω) (h0 : ξ z = 0) : D z = 0 := by
    obtain ⟨M, hM⟩ := hb z hz
    simpa [h0] using hM.self_of_nhds
  -- The rank-one coefficient carrying `ξ` to `-D` on `Ω`.
  obtain ⟨c, hc0, C, hCm, hCx, hCn⟩ := exists_clm_apply_eq (𝕜 := ℝ)
    (y := Ω.indicator (-D)) (x := ξ) (μ := volume.restrict Ω)
    ((hDc.neg.aestronglyMeasurable hΩ.measurableSet).congr
      (indicator_ae_eq_restrict hΩ.measurableSet.nullMeasurableSet).symm)
    (hξ.continuousOn.aestronglyMeasurable hΩ.measurableSet) fun t h0 ↦ by
      by_cases ht : t ∈ Ω
      · simp [indicator_of_mem ht, hD0 t ht h0]
      · exact indicator_of_notMem ht _
  refine ⟨C, hCm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hb z hz
    refine ⟨c * |M|, (hM.and (hΩ.mem_nhds hz)).mono fun w ⟨hw, hwΩ⟩ ↦ (hCn w).trans ?_⟩
    gcongr
    rw [indicator_of_mem hwΩ, Pi.neg_apply, norm_neg]
    exact div_le_of_le_mul₀ (norm_nonneg _) (abs_nonneg _)
      (hw.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)))
  · rw [hCx z, indicator_of_mem hz, Pi.neg_apply, add_neg_cancel]

/-- **Unique continuation for a Cauchy–Riemann differential inequality.** On a connected open set
`Ω`, a `C¹` map `ξ` into a finite-dimensional real normed space with
`‖∂ₛξ + J ∂ₜξ‖ ≤ M ‖ξ‖` near every zero of `ξ` in `Ω`, for a `C¹` field `J` of complex
structures, `J(z)² = -1`, that vanishes on a nonempty open subset of `Ω` vanishes on `Ω`. -/
private theorem eqOn_zero_of_contDiffOn_of_eqOn_zero_of_norm_le (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hJ : ContDiffOn ℝ 1 J Ω)
    (hJJ : ∀ z ∈ Ω, J z ∘L J z = -ContinuousLinearMap.id ℝ V) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hb : ∀ z ∈ Ω, ξ z = 0 →
      ∃ M, ∀ᶠ w in 𝓝 z, ‖fderiv ℝ ξ w 1 + J w (fderiv ℝ ξ w I)‖ ≤ M * ‖ξ w‖)
    {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω) (h₀ : EqOn ξ 0 U) :
    EqOn ξ 0 Ω := by
  obtain ⟨C, hCm, hCb, heq⟩ := exists_coeff_of_norm_le hΩ hJ.continuousOn hξ hb
  exact eqOn_zero_of_contDiffOn_of_eqOn_zero_of_complexStructure hΩ hΩc hJ hJJ hξ hCm hCb heq hU
    hUne hUΩ h₀

end Inequality

section RealInequality

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : Set (ℝ × ℝ)} {J : ℝ × ℝ → V →L[ℝ] V} {ξ : ℝ × ℝ → V}

/-- In the complex coordinate `Complex.equivRealProdCLM`, the Cauchy–Riemann inequality on `ℝ × ℝ`
near the zeros of `ξ` becomes the inequality near the zeros of `ξ ∘ Complex.equivRealProdCLM`
that the unique continuation theorems on `ℂ` ask for. -/
private theorem exists_eventually_norm_le_comp_equivRealProdCLM
    (hb : ∀ z ∈ Ω, ξ z = 0 → ∃ M, ∀ᶠ w in 𝓝 z,
      ‖fderiv ℝ ξ w stdComplexLineReal + J w (fderiv ℝ ξ w stdComplexLineImag)‖ ≤ M * ‖ξ w‖) :
    ∀ z ∈ equivRealProdCLM ⁻¹' Ω, (ξ ∘ equivRealProdCLM) z = 0 → ∃ M, ∀ᶠ w in 𝓝 z,
      ‖fderiv ℝ (ξ ∘ equivRealProdCLM) w 1 +
        (J ∘ equivRealProdCLM) w (fderiv ℝ (ξ ∘ equivRealProdCLM) w I)‖ ≤
        M * ‖(ξ ∘ equivRealProdCLM) w‖ := fun z hz h ↦
  (hb _ hz h).imp fun _ hM ↦ (equivRealProdCLM.continuous.tendsto z).eventually hM |>.mono
    fun w hw ↦ by rwa [fderiv_comp_equivRealProdCLM_one, fderiv_comp_equivRealProdCLM_I]

variable [FiniteDimensional ℝ V]

/-- **Unique continuation for a Cauchy–Riemann differential inequality on `ℝ × ℝ`.** On a
connected open set `Ω ⊆ ℝ × ℝ`, a `C¹` map `ξ` into a finite-dimensional real normed space with
`‖∂ₛξ + J ∂ₜξ‖ ≤ M ‖ξ‖` near every zero of `ξ` in `Ω`, for a `C¹` field `J` of complex
structures, `J(z)² = -1`, that vanishes on a nonempty open subset of `Ω` vanishes on `Ω`. -/
private theorem eqOn_zero_of_contDiffOn_of_eqOn_zero_of_norm_fderiv_le
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hJ : ContDiffOn ℝ 1 J Ω)
    (hJJ : ∀ z ∈ Ω, J z ∘L J z = -ContinuousLinearMap.id ℝ V) (hξ : ContDiffOn ℝ 1 ξ Ω)
    (hb : ∀ z ∈ Ω, ξ z = 0 → ∃ M, ∀ᶠ w in 𝓝 z,
      ‖fderiv ℝ ξ w stdComplexLineReal + J w (fderiv ℝ ξ w stdComplexLineImag)‖ ≤ M * ‖ξ w‖)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω) (h₀ : EqOn ξ 0 U) :
    EqOn ξ 0 Ω := by
  set e := Complex.equivRealProdCLM
  obtain ⟨z₁, hz₁⟩ := hUne
  exact (eqOn_zero_of_contDiffOn_of_eqOn_zero_of_norm_le (hΩ.preimage e.continuous)
    ((e.toHomeomorph.isPreconnected_preimage).2 hΩc)
    (hJ.comp_continuousLinearMap (e : ℂ →L[ℝ] ℝ × ℝ)) (fun w hw ↦ hJJ (e w) hw)
    (hξ.comp_continuousLinearMap (e : ℂ →L[ℝ] ℝ × ℝ))
    (exists_eventually_norm_le_comp_equivRealProdCLM hb) (hU.preimage e.continuous)
    ⟨e.symm z₁, by simpa using hz₁⟩ (preimage_mono hUΩ) fun w hw ↦ h₀ hw).cancel_right
    e.surjective.surjOn_preimage

end RealInequality

section Lipschitz

variable {𝕂 : Type*} [RCLike 𝕂]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕂 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕂 X] {p : P}

/-- **A `C¹` family is Lipschitz between two graphs meeting at a point.** If `f` is `C¹` at
`(p, ψ p)` and two maps `ψ` and `φ`, continuous at `p`, agree at `p`, then near `p` the values of
`f` along the two graphs differ by at most a fixed multiple of `‖ψ q - φ q‖`. -/
private theorem exists_eventually_norm_sub_le {f : P × E → X} {ψ φ : P → E}
    (hf : ContDiffAt 𝕂 1 f (p, ψ p)) (hψ : ContinuousAt ψ p) (hφ : ContinuousAt φ p)
    (h : ψ p = φ p) :
    ∃ K : ℝ≥0, ∀ᶠ q in nhds p, ‖f (q, ψ q) - f (q, φ q)‖ ≤ K * ‖ψ q - φ q‖ := by
  obtain ⟨K, t, ht, hK⟩ := hf.exists_lipschitzOnWith
  have hψ' : ∀ᶠ q in nhds p, (q, ψ q) ∈ t := (continuousAt_id.prodMk hψ).preimage_mem_nhds ht
  have hφ' : ∀ᶠ q in nhds p, (q, φ q) ∈ t :=
    (continuousAt_id.prodMk hφ).preimage_mem_nhds (by simpa [h] using ht)
  refine ⟨K, ?_⟩
  filter_upwards [hψ', hφ'] with q h₁ h₂
  simpa [dist_eq_norm, Prod.dist_eq] using hK.dist_le_mul _ h₁ _ h₂

end Lipschitz

/-- Smoothness of composition along a graph. -/
private theorem contDiffOn_comp_graph {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ∞ω} {s : Set E} {J : E → G → F} {u : E → G}
    (hJ : ∀ z ∈ s, ContDiffAt ℝ n (fun p : E × G ↦ J p.1 p.2) (z, u z))
    (hu : ContDiffOn ℝ n u s) : ContDiffOn ℝ n (fun z ↦ J z (u z)) s :=
  fun z hz ↦ (hJ z hz).comp₂_contDiffWithinAt contDiffWithinAt_id (hu z hz)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {u v : ℝ × ℝ → V} {Ω : Set (ℝ × ℝ)}

/-- **The difference of two Floer operators.** At a point where `u` and `v` are differentiable,
with `w = u - v`, the difference of their Floer operators is the Cauchy–Riemann operator
`∂ₛw + J(z, u) ∂ₜw` of `w` for the structure along `u`, corrected by the differences of the
Hamiltonian vector fields and of the structures at the two values:
`F(u) - F(v) = ∂ₛw + J(z, u) ∂ₜw - (X_{K_s}(u) - X_{K_s}(v)) - J(z, u) (X_{K_t}(u) - X_{K_t}(v))
  + (J(z, u) - J(z, v)) (∂ₜv - X_{K_t}(v))`. -/
private theorem floerOperator_sub_floerOperator (σ : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    {u v : ℝ × ℝ → V} {z : ℝ × ℝ} (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    σ.floerOperator J Ks Kt u z - σ.floerOperator J Ks Kt v z =
      fderiv ℝ (u - v) z stdComplexLineReal + J z (u z) (fderiv ℝ (u - v) z stdComplexLineImag) -
        (σ.hamiltonianVectorField (Ks z) (u z) - σ.hamiltonianVectorField (Ks z) (v z)) -
        J z (u z) (σ.hamiltonianVectorField (Kt z) (u z) - σ.hamiltonianVectorField (Kt z) (v z)) +
        (J z (u z) - J z (v z))
          (fderiv ℝ v z stdComplexLineImag - σ.hamiltonianVectorField (Kt z) (v z)) := by
  simp only [SymplecticForm.floerOperator_def, fderiv_sub hu hv, _root_.sub_apply, map_sub]
  abel

/-- **The difference of two Floer solutions obeys a Cauchy–Riemann inequality.** Let `u` and `v` be
`C¹` solutions of the Floer equation `∂ₛu - X_{K_s}(u) + J(z, u)(∂ₜu - X_{K_t}(u)) = 0` on an open
set `Ω ⊆ ℝ × ℝ`, with a coincidence `u z₀ = v z₀` at `z₀ ∈ Ω`, and let `J` be `C¹` and the
Hamiltonians `K_s`, `K_t` be `C²` near `(z₀, u z₀)`. Near `z₀`, the Lipschitz bounds of `J` and
of the Hamiltonian vector fields near the common value give `‖∂ₛw + J(z, u z) ∂ₜw‖ ≤ M ‖w‖` for
the difference `w = u - v` and some constant `M`. -/
private theorem exists_eventually_norm_le_of_floerOperator_eq_zero (hΩ : IsOpen Ω) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ Ω) (hJ : ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × V ↦ J p.1 p.2) (z₀, u z₀))
    (hKs : ContDiffAt ℝ 2 (uncurry Ks) (z₀, u z₀)) (hKt : ContDiffAt ℝ 2 (uncurry Kt) (z₀, u z₀))
    (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω)
    (hFu : ∀ z ∈ Ω, σ.floerOperator J Ks Kt u z = 0)
    (hFv : ∀ z ∈ Ω, σ.floerOperator J Ks Kt v z = 0) (h : u z₀ = v z₀) :
    ∃ M, ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ (u - v) z stdComplexLineReal +
      J z (u z) (fderiv ℝ (u - v) z stdComplexLineImag)‖ ≤ M * ‖(u - v) z‖ := by
  have hΩz := hΩ.mem_nhds hz₀
  have huc : ContinuousAt u z₀ := hu.continuousOn.continuousAt hΩz
  have hvc : ContinuousAt v z₀ := hv.continuousOn.continuousAt hΩz
  have hXs := σ.contDiffAt_hamiltonianVectorField_uncurry (n := 1) hKs
  have hXt := σ.contDiffAt_hamiltonianVectorField_uncurry (n := 1) hKt
  -- The data differ along the two graphs by at most a multiple of `‖u - v‖`.
  obtain ⟨LJ, hLJ⟩ := exists_eventually_norm_sub_le hJ huc hvc h
  obtain ⟨Ls, hLs⟩ := exists_eventually_norm_sub_le hXs huc hvc h
  obtain ⟨Lt, hLt⟩ := exists_eventually_norm_sub_le hXt huc hvc h
  -- The structure along `u` and the factor `b = ∂ₜv - X_{K_t}(v)` are bounded near `z₀`.
  have hJu : ContinuousAt (fun z ↦ J z (u z)) z₀ :=
    hJ.continuousAt.comp_of_eq (continuousAt_id.prodMk huc) rfl
  set b : ℝ × ℝ → V := fun z ↦
    fderiv ℝ v z stdComplexLineImag - σ.hamiltonianVectorField (Kt z) (v z)
  have hb : ContinuousAt b z₀ :=
    ((((hv.continuousOn_fderiv_of_isOpen hΩ le_rfl).continuousAt hΩz).clm_apply
      continuousAt_const).sub (hXt.continuousAt.comp_of_eq (continuousAt_id.prodMk hvc)
        (by simp [h])))
  refine ⟨Ls + (‖J z₀ (u z₀)‖ + 1) * Lt + LJ * (‖b z₀‖ + 1), ?_⟩
  filter_upwards [hΩz, hLJ, hLs, hLt, hJu.norm.eventually (gt_mem_nhds (lt_add_one _)),
    hb.norm.eventually (gt_mem_nhds (lt_add_one _))] with z hz hJ' hs ht' hJz hbz
  -- Subtracting the two Floer equations expresses the operator through differences of the data.
  have hkey := floerOperator_sub_floerOperator σ J Ks Kt
    ((hu.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz))
    ((hv.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz))
  rw [hFu z hz, hFv z hz, sub_zero] at hkey
  have hD : fderiv ℝ (u - v) z stdComplexLineReal +
      J z (u z) (fderiv ℝ (u - v) z stdComplexLineImag) =
        (σ.hamiltonianVectorField (Ks z) (u z) - σ.hamiltonianVectorField (Ks z) (v z)) +
        J z (u z) (σ.hamiltonianVectorField (Kt z) (u z) - σ.hamiltonianVectorField (Kt z) (v z)) -
        (J z (u z) - J z (v z)) (b z) := by
    linear_combination (norm := module) -hkey
  rw [hD, Pi.sub_apply]
  calc _ ≤ ‖σ.hamiltonianVectorField (Ks z) (u z) - σ.hamiltonianVectorField (Ks z) (v z)‖ +
          ‖J z (u z)‖ * ‖σ.hamiltonianVectorField (Kt z) (u z) -
            σ.hamiltonianVectorField (Kt z) (v z)‖ + ‖J z (u z) - J z (v z)‖ * ‖b z‖ :=
        norm_sub_le_of_le (norm_add_le_of_le le_rfl ((J z (u z)).le_opNorm _))
          ((J z (u z) - J z (v z)).le_opNorm _)
    _ ≤ Ls * ‖u z - v z‖ + (‖J z₀ (u z₀)‖ + 1) * (Lt * ‖u z - v z‖) +
          LJ * ‖u z - v z‖ * (‖b z₀‖ + 1) := by
        gcongr
    _ = _ := by ring

/-- **Unique continuation for Floer solutions.** Let `J` be `C¹` and the Hamiltonians `K_s`, `K_t`
be `C²` near the graph of `u` over a connected open set `Ω ⊆ ℝ × ℝ`, with `J(z, u z)² = -1` on
`Ω`. Two `C¹` solutions `u`, `v` of the Floer equation on `Ω` that agree on a nonempty open subset
of `Ω` agree on `Ω`. -/
private theorem eqOn_of_floerOperator_eq_zero_of_eqOn (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hJ : ∀ z ∈ Ω, ContDiffAt ℝ 1 (fun p : (ℝ × ℝ) × V ↦ J p.1 p.2) (z, u z))
    (hJJ : ∀ z ∈ Ω, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
    (hKs : ∀ z ∈ Ω, ContDiffAt ℝ 2 (uncurry Ks) (z, u z))
    (hKt : ∀ z ∈ Ω, ContDiffAt ℝ 2 (uncurry Kt) (z, u z)) (hu : ContDiffOn ℝ 1 u Ω)
    (hv : ContDiffOn ℝ 1 v Ω) (hFu : ∀ z ∈ Ω, σ.floerOperator J Ks Kt u z = 0)
    (hFv : ∀ z ∈ Ω, σ.floerOperator J Ks Kt v z = 0) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUne : U.Nonempty) (hUΩ : U ⊆ Ω) (h₀ : EqOn u v U) : EqOn u v Ω := by
  have h : EqOn (u - v) 0 Ω :=
    eqOn_zero_of_contDiffOn_of_eqOn_zero_of_norm_fderiv_le hΩ hΩc (contDiffOn_comp_graph hJ hu)
      hJJ (hu.sub hv)
      (fun z hz h ↦ exists_eventually_norm_le_of_floerOperator_eq_zero hΩ hz (hJ z hz) (hKs z hz)
        (hKt z hz) hu hv hFu hFv (sub_eq_zero.1 h)) hU hUne hUΩ
      fun z hz ↦ sub_eq_zero.2 (h₀ hz)
  exact fun z hz ↦ sub_eq_zero.1 (h hz)

/-- **A Floer solution on a band agreeing with a translate on an open set agrees with it on the
band.** Let `T ⊆ ℝ` be open and preconnected, and let `u` be a map, `C¹` on the band `ℝ × T`,
solving the Floer equation `∂ₛu + J_t(u)(∂ₜu - X_{H_t}(u)) = 0` there, for a `C¹` family `J_t` with
`J_t(u)² = -1` along `u` on the band and a `C²` Hamiltonian `H`. If `u(s + c, t) = u(s, t)` on a
nonempty open subset of the band, then `u(s + c, t) = u(s, t)` on the whole band. For `T = (0, 1)`
the band is the strip of Floer trajectories between two Lagrangians. -/
theorem eqOn_comp_add_of_floerOperator_eq_zero_of_eqOn {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {T : Set ℝ} (hT : IsOpen T) (hTc : IsPreconnected T)
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ J p.1 p.2))
    (hJJ : ∀ z ∈ univ ×ˢ T, J z.2 (u z) ∘L J z.2 (u z) = -ContinuousLinearMap.id ℝ V)
    (hH : ContDiff ℝ 2 (uncurry H)) (hu : ContDiffOn ℝ 1 u (univ ×ˢ T))
    (hF : ∀ z ∈ univ ×ˢ T, σ.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    {c : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUT : U ⊆ univ ×ˢ T)
    (hUc : EqOn u (fun z ↦ u (z + (c, 0))) U) : EqOn u (fun z ↦ u (z + (c, 0))) (univ ×ˢ T) := by
  -- The translate solves the same equation on the band, because the data do not depend on `s`.
  have hFc (z) (hz : z ∈ univ ×ˢ T) : σ.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) (fun z ↦ u (z + (c, 0))) z = 0 := by
    have h := σ.floerOperator_comp_sub J H u (-c) z
    have he : (fun w ↦ u (w - (-c, 0))) = fun w ↦ u (w + (c, 0)) := by
      ext w
      rw [sub_eq_add_neg, Prod.neg_mk, neg_neg, neg_zero]
    rw [he] at h
    rw [h]
    exact hF _ ⟨mem_univ _, by simpa using hz.2⟩
  have hJ' : ContDiff ℝ 1 (fun p : (ℝ × ℝ) × V ↦ J p.1.2 p.2) :=
    hJ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hKs : ContDiff ℝ 2 (uncurry fun (_ : ℝ × ℝ) (_ : V) ↦ (0 : ℝ)) := contDiff_const
  have hKt : ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) ↦ H p.2) :=
    hH.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  exact eqOn_of_floerOperator_eq_zero_of_eqOn (isOpen_univ.prod hT)
    (isPreconnected_univ.prod hTc) (fun _ _ ↦ hJ'.contDiffAt) hJJ (fun _ _ ↦ hKs.contDiffAt)
    (fun _ _ ↦ hKt.contDiffAt) hu
    (hu.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz ↦
      ⟨mem_univ _, by simpa using hz.2⟩)
    hF hFc hU hUne hUT hUc

end JainFirst.UREG

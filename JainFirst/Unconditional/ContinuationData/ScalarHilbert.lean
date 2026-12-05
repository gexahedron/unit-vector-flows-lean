module

public import JainFirst.Analysis.SmoothHilbertParameterBall
public import JainFirst.StripCompatibleParameters
public import TauCeti.Analysis.Distribution.TestFunction.Banach
public import TauCeti.Analysis.LocallyConvex.WeightedSynthesis
import all TauCeti.Analysis.Distribution.TestFunction.Banach
import all TauCeti.Analysis.LocallyConvex.WeightedSynthesis
import all Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

/-!
# Separable Hilbert synthesis of compactly supported smooth scalar functions

For any finite-dimensional real normed space `X` and any compact set `K : Compacts X`, the space
`𝓓_{K}(X, ℝ)` of smooth scalar functions supported in `K` is second countable, and weighted
synthesis through `hilbertParameterDiagonal` produces a continuous linear map
`scalarHilbertMap K : HilbertParameters →L[ℝ] 𝓓_{K}(X, ℝ)` with:

* joint `C^∞` smoothness of evaluation in `(b, x) : HilbertParameters × X`;
* dense range in the full `C^∞` supported topology (hence uniform `C^k` approximation for every
  finite order `k`, in particular `C^1` approximation of Hamiltonian potentials);
* explicit linear bounds on every finite-order derivative norm in terms of `‖b‖`.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti TauCeti.NormedContDiffMapSupportedIn TopologicalSpace Topology
open scoped ContDiff Distributions NNReal

namespace JainFirst.Unconditional.ContinuationData

open JainFirst.Analysis JainFirst.UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (K : Compacts X)

/-- Smooth real-valued functions supported in the compact set `K`. -/
abbrev SmoothScalar (K : Compacts X) := 𝓓_{K}(X, ℝ)

/-- The bounded `C^k` reading of a smooth compactly supported scalar function. -/
def scalarFiniteReading (k : ℕ) :
    SmoothScalar K →L[ℝ] NormedContDiffMapSupportedIn X ℝ k K :=
  (NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ X ℝ k K).symm.toContinuousLinearMap.comp
    (ContDiffMapSupportedIn.monoCLM ℝ)

@[simp] theorem scalarFiniteReading_apply (k : ℕ) (f : SmoothScalar K) (x : X) :
    scalarFiniteReading K k f x = f x := by
  change ((ContDiffMapSupportedIn.monoCLM ℝ f : 𝓓^{(k : ℕ∞)}_{K}(X, ℝ)) : X → ℝ) x = _
  simp

/-- The Fréchet topology on `𝓓_{K}(X, ℝ)` is induced by all finite-order Banach readings. -/
theorem isInducing_scalarFiniteReadings :
    IsInducing (fun f : SmoothScalar K ↦ fun k : ℕ ↦ scalarFiniteReading K k f) := by
  let R := fun f : SmoothScalar K ↦ fun k : ℕ ↦ scalarFiniteReading K k f
  let T := fun (g : (k : ℕ) → NormedContDiffMapSupportedIn X ℝ k K) ↦ fun k : ℕ ↦
    ContDiffMapSupportedIn.structureMapCLM ℝ (k : ℕ∞) k
      ((NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ X ℝ k K) (g k))
  have hR : Continuous R := continuous_pi fun k ↦ (scalarFiniteReading K k).continuous
  have hT : Continuous T := continuous_pi fun k ↦
    (ContDiffMapSupportedIn.structureMapCLM ℝ (k : ℕ∞) k).continuous.comp
      ((NormedContDiffMapSupportedIn.continuousLinearEquiv ℝ X ℝ k K).continuous.comp
        (continuous_apply k))
  apply IsInducing.of_comp hR hT
  have heq : T ∘ R = fun f : SmoothScalar K ↦ fun k : ℕ ↦
      ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ k f := by
    funext f k
    ext x : 1
    simp only [T, R, Function.comp_apply, scalarFiniteReading, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have hd := congrFun (ContDiffMapSupportedIn.structureMapCLM_top_apply ℝ (i := k) f) x
    rw [hd]
    have hr := congrFun
      (ContDiffMapSupportedIn.structureMapCLM_apply ℝ (n := (k : ℕ∞)) (K := K)
        (i := k) (ContDiffMapSupportedIn.monoCLM ℝ (K₂ := K) f)) x
    rw [hr]
    simp only [le_refl, ite_true]
    have hm' : ((ContDiffMapSupportedIn.monoCLM ℝ (K₂ := K) f : 𝓓^{(k : ℕ∞)}_{K}(X, ℝ)) : X → ℝ) =
        f := by
      ext y
      simp
    rw [hm']
  rw [heq]
  exact (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ).isInducing

/-- The space `𝓓_{K}(X, ℝ)` of smooth compactly supported scalar functions is second countable. -/
instance secondCountable_smoothScalar : SecondCountableTopology (SmoothScalar K) :=
  (isInducing_scalarFiniteReadings K).secondCountableTopology

def scalarSeminorms : SeminormFamily ℝ (SmoothScalar K) ℕ :=
  ContDiffMapSupportedIn.seminorm ℝ X ℝ ⊤ K

theorem scalarWithSeminorms : WithSeminorms (scalarSeminorms K) :=
  ContDiffMapSupportedIn.withSeminorms ..

def scalarTestSequence : ℕ → SmoothScalar K :=
  denseSeq (SmoothScalar K)

def scalarBounds (k n : ℕ) : ℝ≥0 :=
  ⟨scalarSeminorms K k (scalarTestSequence K n), apply_nonneg _ _⟩

theorem scalarBound (k n : ℕ) :
    scalarSeminorms K k (scalarTestSequence K n) ≤ scalarBounds K k n := le_rfl

/-- Continuous linear synthesis from `HilbertParameters` into smooth scalar functions supported
in `K`. -/
def scalarHilbertMap : HilbertParameters →L[ℝ] SmoothScalar K :=
  (weightedSynthesis (scalarWithSeminorms K) (scalarBound K)).comp hilbertParameterDiagonal

/-- The `C^k` Banach reading of `scalarHilbertMap K`. -/
def scalarHilbertReading (k : ℕ) :
    HilbertParameters →L[ℝ] NormedContDiffMapSupportedIn X ℝ k K :=
  (scalarFiniteReading K k).comp (scalarHilbertMap K)

@[simp] theorem scalarHilbertReading_apply (k : ℕ) (b : HilbertParameters) (x : X) :
    scalarHilbertReading K k b x = scalarHilbertMap K b x :=
  scalarFiniteReading_apply K k (scalarHilbertMap K b) x

/-- Joint `C^∞` smoothness of evaluation in `(b, x) : HilbertParameters × X`. -/
theorem contDiff_scalarHilbertMap_eval :
    ContDiff ℝ ∞ (fun q : HilbertParameters × X ↦ scalarHilbertMap K q.1 q.2) := by
  rw [contDiff_infty]
  intro k
  have h := (contDiff_supportedEval (X := X) (F := ℝ) (k := k) (K := K)).comp
    (((scalarHilbertReading K k).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  simpa only [Function.comp_def, scalarHilbertReading_apply] using h

/-- Every testing element of the countable dense sequence is hit by a single Hilbert basis
direction, so `scalarHilbertMap K` has dense range in `𝓓_{K}(X, ℝ)`. -/
theorem denseRange_scalarHilbertMap : DenseRange (scalarHilbertMap K) := by
  have hseq : DenseRange (scalarTestSequence K) := denseRange_denseSeq (SmoothScalar K)
  apply hseq.mono
  rintro _ ⟨n, rfl⟩
  let a : ℝ := synthesisWeight (scalarBounds K) n
  refine ⟨lp.single 2 n ((((1 / 2 : ℝ) ^ n)⁻¹) * a), ?_⟩
  rw [scalarHilbertMap, ContinuousLinearMap.comp_apply,
    hilbertParameterDiagonal_single, weightedSynthesis_single]
  have ha : a ≠ 0 := by
    change (synthesisWeight (scalarBounds K) n : ℝ) ≠ 0
    exact_mod_cast (synthesisWeight_pos (scalarBounds K) n).ne'
  rw [show (synthesisWeight (scalarBounds K) n : ℝ) = a from rfl, div_self ha, one_smul]

/-- For every finite order `k`, `scalarHilbertMap K b` has `k`-th derivative bounded uniformly on
`X` by a constant times `‖b‖`. -/
theorem scalarHilbertMap_norm_iteratedFDeriv_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : HilbertParameters) (x : X),
      ‖iteratedFDeriv ℝ k (fun y ↦ scalarHilbertMap K b y) x‖ ≤ C * ‖b‖ := by
  refine ⟨‖scalarHilbertReading K k‖, norm_nonneg _, fun b x ↦ ?_⟩
  have h1 := (scalarHilbertReading K k b).norm_iteratedFDeriv_le_norm (le_refl k) x
  have h2 := (scalarHilbertReading K k).le_opNorm b
  have hfun : (scalarHilbertReading K k b : X → ℝ) =
      fun y ↦ scalarHilbertMap K b y := funext (scalarHilbertReading_apply K k b)
  rw [hfun] at h1
  exact h1.trans h2

/-- Pointwise value bound for `scalarHilbertMap K b`, linear in `‖b‖`. -/
theorem scalarHilbertMap_abs_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : HilbertParameters) (x : X),
      |scalarHilbertMap K b x| ≤ C * ‖b‖ := by
  obtain ⟨C, hC, h⟩ := scalarHilbertMap_norm_iteratedFDeriv_le K 0
  refine ⟨C, hC, fun b x ↦ ?_⟩
  simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h b x

/-- First-derivative bound for `scalarHilbertMap K b`, linear in `‖b‖`. -/
theorem scalarHilbertMap_norm_fderiv_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : HilbertParameters) (x : X),
      ‖fderiv ℝ (fun y ↦ scalarHilbertMap K b y) x‖ ≤ C * ‖b‖ := by
  obtain ⟨C, hC, h⟩ := scalarHilbertMap_norm_iteratedFDeriv_le K 1
  refine ⟨C, hC, fun b x ↦ ?_⟩
  simpa only [norm_iteratedFDeriv_one] using h b x

/-- Uniform `C^1` approximation: every smooth scalar function supported in `K` is the limit in
`NormedContDiffMapSupportedIn X ℝ 1 K` (hence uniformly in value and first derivative) of a
sequence `scalarHilbertMap K (b n)`. -/
theorem exists_seq_tendsto_scalarHilbertReading_one (f : SmoothScalar K) :
    ∃ b : ℕ → HilbertParameters,
      Tendsto (fun n ↦ scalarHilbertReading K 1 (b n)) atTop (𝓝 (scalarFiniteReading K 1 f)) := by
  have hmem : scalarFiniteReading K 1 f ∈ closure (range (scalarHilbertReading K 1)) := by
    have hf : f ∈ closure (range (scalarHilbertMap K)) := denseRange_scalarHilbertMap K f
    have himg : scalarFiniteReading K 1 f ∈
        (scalarFiniteReading K 1) '' closure (range (scalarHilbertMap K)) := ⟨f, hf, rfl⟩
    have hsub := image_closure_subset_closure_image (scalarFiniteReading K 1).continuous
      (s := range (scalarHilbertMap K))
    have hrange : (scalarFiniteReading K 1) '' range (scalarHilbertMap K) =
        range (scalarHilbertReading K 1) := by
      rw [← Set.range_comp]
      rfl
    rw [hrange] at hsub
    exact hsub himg
  rw [mem_closure_iff_seq_limit] at hmem
  obtain ⟨y, hy, hlim⟩ := hmem
  choose b hb using hy
  refine ⟨b, ?_⟩
  simpa only [hb] using hlim

/-- Explicit uniform `C^0` and `C^1` approximation of any smooth scalar function supported in `K`
by elements of the Hilbert synthesis range. -/
theorem exists_seq_uniform_C1_approx (f : SmoothScalar K) :
    ∃ b : ℕ → HilbertParameters, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x : X,
      |scalarHilbertMap K (b n) x - f x| < ε ∧
        ‖fderiv ℝ (fun y ↦ scalarHilbertMap K (b n) y) x - fderiv ℝ (fun y ↦ f y) x‖ < ε := by
  obtain ⟨b, hb⟩ := exists_seq_tendsto_scalarHilbertReading_one K f
  refine ⟨b, fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hb ε hε] with n hn x
  rw [dist_eq_norm] at hn
  let d : NormedContDiffMapSupportedIn X ℝ 1 K :=
    scalarHilbertReading K 1 (b n) - scalarFiniteReading K 1 f
  have hd_apply (y : X) : d y = scalarHilbertMap K (b n) y - f y := by
    change scalarHilbertReading K 1 (b n) y - scalarFiniteReading K 1 f y = _
    simp
  have hfun : (d : X → ℝ) = fun y ↦ scalarHilbertMap K (b n) y - f y := funext hd_apply
  have h0 : |scalarHilbertMap K (b n) x - f x| < ε := by
    have hle := d.norm_iteratedFDeriv_le_norm (Nat.zero_le 1) x
    rw [norm_iteratedFDeriv_zero, hd_apply, Real.norm_eq_abs] at hle
    exact hle.trans_lt hn
  have h1 : ‖fderiv ℝ (fun y ↦ scalarHilbertMap K (b n) y) x - fderiv ℝ (fun y ↦ f y) x‖ < ε := by
    have hle := d.norm_iteratedFDeriv_le_norm (le_refl 1) x
    rw [norm_iteratedFDeriv_one, hfun] at hle
    have hd1 : DifferentiableAt ℝ (fun y ↦ scalarHilbertMap K (b n) y) x :=
      ((scalarHilbertMap K (b n)).contDiff.differentiable (by simp)).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun y ↦ f y) x :=
      (f.contDiff.differentiable (by simp)).differentiableAt
    rw [fderiv_fun_sub hd1 hd2] at hle
    exact hle.trans_lt hn
  exact ⟨h0, h1⟩

end JainFirst.Unconditional.ContinuationData

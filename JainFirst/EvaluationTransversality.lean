module

public import JainFirst.EvaluationCobordism
public import JainFirst.TransversalityPath

/-!
# Generic finite evaluation equations and regular comparison paths

An index-zero universal Fredholm equation has a residual set of regular parameters. When
its parameter fibres are compact, those fibres are finite. A generic endpoint-fixed
perturbation of a path has index one; compactness of its solution band then identifies the
two endpoint mod-two counts. The perturbation can be chosen in any prescribed nonempty open
set on which the compactness assumption holds.

For holomorphic-disc evaluation these results apply after constructing the evaluation-
constrained Cauchy--Riemann equation, its index-zero Fredholm derivative, and its universal
surjectivity. Those geometric hypotheses are not asserted here. The linearized model and
nonlinear-chart interface are in `DiscLinearization`; that interface still requires a
genuine smooth Sobolev chart of maps with curved Lagrangian boundary.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti
open scoped ContDiff Topology

namespace JainFirst

variable {X P Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Regular parameters of a compact index-zero universal Fredholm problem give finite
solution fibres on a residual set. No finiteness hypothesis is imposed on those fibres. -/
theorem residual_finite_regular_indexZero [SecondCountableTopology (X × P)]
    {f : X × P → Y} {c : Y} {k : ℕ∞ω} (hk : 1 ≤ k) (hf : ContDiff ℝ k f)
    (hFred : ∀ z, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm ∧
        ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index = 0)
    (htotal : ∀ z, f z = c → Surjective (fderiv ℝ f z))
    (hcompact : ∀ p, IsCompact {x : X | f (x, p) = c}) :
    ∀ᶠ p in residual P,
      IsRegularParameter f c p ∧ Finite {x : X // f (x, p) = c} := by
  have hreg : ∀ᶠ p in residual P, IsRegularParameter f c p := by
    simpa only [isRegularParameterOn_univ] using
      residual_isRegularParameterOn_of_fredholm (U := univ)
        (fun _ _ _ ↦ hf.contDiffAt) (fun z _ hz ↦ (hFred z hz).1)
        (fun z _ hz ↦ htotal z hz) (fun z _ hz ↦ by simpa [(hFred z hz).2] using hk)
  filter_upwards [hreg] with p hp
  refine ⟨hp, ?_⟩
  have hslice : ContDiff ℝ k (fun x ↦ f (x, p)) :=
    hf.comp (contDiff_id.prodMk contDiff_const)
  have hd (x : X) := fderiv_fixedParameter ((hf.of_le hk).differentiable one_ne_zero (x, p))
  exact finite_regularFredholmLevelSet hk hslice
    (fun x hx ↦ by rw [hd x]; exact (hFred (x, p) hx).1)
    (fun x hx ↦ by rw [hd x]; exact isRegularParameter_iff.1 hp x hx)
    (fun x hx ↦ by rw [hd x]; exact (hFred (x, p) hx).2) (hcompact p)

/-- A compact index-zero Fredholm problem has a regular endpoint-fixed comparison path
with finite endpoint fibres of equal mod-two count. The family of paths is the integrated
`γ(t) + t(1-t)q` construction, and `q` may be chosen in any specified nonempty open set.
Compactness is required only for parameters in that set. -/
theorem exists_endpointFixed_modTwo_count_eq
    [SecondCountableTopology ((X × ℝ) × P)]
    {f : X × P → Y} {γ : ℝ → P} {c : Y} {k : ℕ∞ω}
    (hk : (2 : ℕ∞ω) ≤ k) (hf : ContDiff ℝ k f) (hγ : ContDiff ℝ k γ)
    (hFred : ∀ z, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm ∧
        ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index = 0)
    (htotal : ∀ z, f z = c → Surjective (fderiv ℝ f z))
    (h₀ : IsRegularParameter f c (γ 0)) (h₁ : IsRegularParameter f c (γ 1))
    {U : Set P} (hU : IsOpen U) (hne : U.Nonempty)
    (hcompact : ∀ q ∈ U, IsCompact {w : X × ℝ |
      perturbationPathEquation f (endpointFixedPerturbation γ) (w, q) = c ∧
        w.2 ∈ Icc (0 : ℝ) 1}) :
    ∃ q ∈ U,
      IsRegularParameter (perturbationPathEquation f (endpointFixedPerturbation γ)) c q ∧
      Finite {x : X // f (x, γ 0) = c} ∧ Finite {x : X // f (x, γ 1) = c} ∧
      (Nat.card {x : X // f (x, γ 0) = c} : ZMod 2) =
        (Nat.card {x : X // f (x, γ 1) = c} : ZMod 2) := by
  have hk₁ : (1 : ℕ∞ω) ≤ k := (by norm_num : (1 : ℕ∞ω) ≤ 2).trans hk
  have hΓ := contDiff_endpointFixedPerturbation hγ
  have hfD := (hf.of_le hk₁).differentiable one_ne_zero
  have hΓD := (hΓ.of_le hk₁).differentiable one_ne_zero
  have heval (t : ℝ) (q : P) (h0 : t ≠ 0) (h1 : t ≠ 1) :
      Surjective (fderiv ℝ (fun q' ↦ endpointFixedPerturbation γ (t, q')) q) := by
    let a : ℝ := t * (1 - t)
    have ha : a ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1.symm)
    have hd : HasFDerivAt (fun q' ↦ endpointFixedPerturbation γ (t, q'))
        (a • ContinuousLinearMap.id ℝ P) q :=
      ((hasFDerivAt_id (𝕜 := ℝ) q).const_smul a).const_add (γ t)
    rw [hd.fderiv]
    exact fun v ↦ ⟨a⁻¹ • v, by simp [smul_smul, ha]⟩
  have hgeneric := residual_regular_perturbationPath (i := 0) hf hΓ hFred htotal
    (fun q ↦ by simpa only [endpointFixedPerturbation_zero, endpointFixedPerturbation_one]
      using And.intro h₀ h₁) heval (by simpa using hk)
  obtain ⟨q, hq, hqU⟩ := (dense_of_mem_residual hgeneric).exists_mem_open hU hne
  let g : X × ℝ → Y := fun w ↦
    perturbationPathEquation f (endpointFixedPerturbation γ) (w, q)
  have hg : ContDiff ℝ k g :=
    (contDiff_perturbationPathEquation hf hΓ).comp (contDiff_id.prodMk contDiff_const)
  have hgf (w : X × ℝ) (hw : g w = c) :
      (fderiv ℝ g w).IsFredholm ∧ (fderiv ℝ g w).index = 1 := by
    obtain ⟨hF, hi⟩ := isFredholm_index_perturbationPathEquation_slice hfD hΓD
      (hFred (w.1, endpointFixedPerturbation γ (w.2, q)) hw).1
    exact ⟨hF, by simpa only [(hFred _ hw).2, zero_add] using hi⟩
  have hgs (w : X × ℝ) (hw : g w = c) : Surjective (fderiv ℝ g w) := by
    rw [fderiv_fixedParameter
      (((contDiff_perturbationPathEquation hf hΓ).of_le hk₁).differentiable one_ne_zero (w, q))]
    exact isRegularParameter_iff.1 hq w hw
  have hends (t : ℝ) (ht : IsRegularParameter f c (γ t))
      (he : endpointFixedPerturbation γ (t, q) = γ t) : IsRegularParameter g c t := by
    apply (isRegularParameter_perturbationPathEquation_iff hfD hΓD).2
    rwa [he]
  obtain ⟨hfin₀, hfin₁, heq⟩ := finite_modTwo_card_eq_of_fredholm_path hk₁ hg
    (fun w hw ↦ (hgf w hw).1) hgs (fun w hw ↦ (hgf w hw).2)
    (hends 0 h₀ (endpointFixedPerturbation_zero γ q))
    (hends 1 h₁ (endpointFixedPerturbation_one γ q)) (hcompact q hqU)
  simpa only [g, perturbationPathEquation, endpointFixedPerturbation_zero,
    endpointFixedPerturbation_one] using
    (show ∃ q' ∈ U,
      IsRegularParameter (perturbationPathEquation f (endpointFixedPerturbation γ)) c q' ∧
      Finite {x : X // g (x, 0) = c} ∧ Finite {x : X // g (x, 1) = c} ∧
      (Nat.card {x : X // g (x, 0) = c} : ZMod 2) =
        (Nat.card {x : X // g (x, 1) = c} : ZMod 2) from
      ⟨q, hqU, hq, hfin₀, hfin₁, heq⟩)

end JainFirst

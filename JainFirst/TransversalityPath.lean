module

public import JainFirst.ParametricTransversality
import TauCeti.Analysis.Fredholm.Stabilization

/-!
# Transversality for paths of perturbations

For an equation with surjective total derivative on its level, a family of perturbation paths
is universal when the path parameters surject onto perturbation directions away from the two
endpoints. At the endpoints it is enough that the prescribed perturbations are regular. Adjoining
time adds one to the Fredholm index.

In particular, every base path has the finite-dimensional family obtained by adding
`t (1 - t) • q`. This keeps both endpoints fixed and permits generic arbitrarily small choices
of `q` in the original perturbation space.
-/

public noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Module Set TauCeti
open scoped ContDiff Topology

namespace JainFirst

variable {X P Q Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The equation for a family of perturbation paths `γ (t, q)`, where `q` selects a path. -/
@[expose]
def perturbationPathEquation (f : X × P → Y) (γ : ℝ × Q → P) (z : (X × ℝ) × Q) : Y :=
  f (z.1.1, γ (z.1.2, z.2))

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The path equation is as smooth as the original equation and the path family. -/
theorem contDiff_perturbationPathEquation {f : X × P → Y} {γ : ℝ × Q → P} {k : ℕ∞ω}
    (hf : ContDiff ℝ k f) (hγ : ContDiff ℝ k γ) :
    ContDiff ℝ k (perturbationPathEquation f γ) :=
  hf.comp ((contDiff_fst.comp contDiff_fst).prodMk
    (hγ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))

omit [CompleteSpace X] [CompleteSpace Y] in
/-- At a fixed path and time the state derivative agrees with that of the original equation. -/
theorem fderiv_perturbationPathEquation_state {f : X × P → Y} {γ : ℝ × Q → P} {q : Q}
    {x : X} {t : ℝ} (hf : Differentiable ℝ f) (hγ : Differentiable ℝ γ) :
    (fderiv ℝ (fun w : X × ℝ ↦ perturbationPathEquation f γ (w, q)) (x, t)).comp
        (ContinuousLinearMap.inl ℝ X ℝ) =
      (fderiv ℝ f (x, γ (t, q))).comp (ContinuousLinearMap.inl ℝ X P) := by
  have hg : Differentiable ℝ (fun w : X × ℝ ↦ perturbationPathEquation f γ (w, q)) := by
    unfold perturbationPathEquation
    fun_prop
  rw [← fderiv_fixedParameter (hg (x, t)), ← fderiv_fixedParameter (hf (x, γ (t, q)))]
  rfl

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A fixed-time path equation is regular exactly when its perturbation parameter is regular. -/
theorem isRegularParameter_perturbationPathEquation_iff {f : X × P → Y} {γ : ℝ × Q → P}
    {c : Y} {q : Q} {t : ℝ} (hf : Differentiable ℝ f) (hγ : Differentiable ℝ γ) :
    IsRegularParameter (fun w : X × ℝ ↦ perturbationPathEquation f γ (w, q)) c t ↔
      IsRegularParameter f c (γ (t, q)) := by
  simp only [isRegularParameter_iff, fderiv_perturbationPathEquation_state hf hγ]
  rfl

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Adjoining the path time gives a Fredholm derivative of index one greater than the original
state derivative. This holds at every point whose state derivative is Fredholm. -/
theorem isFredholm_index_perturbationPathEquation_slice {f : X × P → Y} {γ : ℝ × Q → P}
    {q : Q} {x : X} {t : ℝ} (hf : Differentiable ℝ f) (hγ : Differentiable ℝ γ)
    (hFred : ((fderiv ℝ f (x, γ (t, q))).comp
      (ContinuousLinearMap.inl ℝ X P)).IsFredholm) :
    let D := fderiv ℝ (fun w : X × ℝ ↦ perturbationPathEquation f γ (w, q)) (x, t)
    D.IsFredholm ∧ D.index =
      ((fderiv ℝ f (x, γ (t, q))).comp (ContinuousLinearMap.inl ℝ X P)).index + 1 := by
  dsimp only
  let D := fderiv ℝ (fun w : X × ℝ ↦ perturbationPathEquation f γ (w, q)) (x, t)
  let A := D.comp (ContinuousLinearMap.inl ℝ X ℝ)
  let B := D.comp (ContinuousLinearMap.inr ℝ X ℝ)
  have hA : A = (fderiv ℝ f (x, γ (t, q))).comp (ContinuousLinearMap.inl ℝ X P) :=
    fderiv_perturbationPathEquation_state hf hγ
  have hAF : A.IsFredholm := by rwa [hA]
  let : FiniteDimensional ℝ A.ker := hAF.finite_ker
  let : FiniteDimensional ℝ (Y ⧸ A.range) := hAF.finite_coker
  change D.IsFredholm ∧ D.index = _ + 1
  rw [← hA]
  have hcop : A.coprod B = D := ContinuousLinearMap.coprod_comp_inl_inr D
  rw [← hcop]
  exact ⟨hAF.coprod_of_finiteDimensional B, by
    simpa only [finrank_self, Nat.cast_one] using A.index_coprod B⟩

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem surjective_fderiv_pathFamily {f : X × P → Y} {γ : ℝ × Q → P}
    {x : X} {t : ℝ} {q : Q} (hf : Differentiable ℝ f) (hγ : Differentiable ℝ γ)
    (hF : Surjective (fderiv ℝ f (x, γ (t, q))))
    (hΓ : Surjective (fderiv ℝ (fun q' ↦ γ (t, q')) q)) :
    Surjective (fderiv ℝ (perturbationPathEquation f γ) ((x, t), q)) := by
  let A := fderiv ℝ (fun q' ↦ γ (t, q')) q
  have hslice : Differentiable ℝ (fun q' ↦ γ (t, q')) := by fun_prop
  let e : X × Q → (X × ℝ) × Q := fun w ↦ ((w.1, t), w.2)
  let u : X × Q → X × P := fun w ↦ (w.1, γ (t, w.2))
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (p := (x, q))
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := (x, q))
  have he := (hfst.prodMk (hasFDerivAt_const t (x, q))).prodMk hsnd
  have hu := hfst.prodMk ((hslice q).hasFDerivAt.comp (x, q) hsnd)
  let L : X × Q →L[ℝ] X × P := (ContinuousLinearMap.fst ℝ X Q).prod
    (A.comp (ContinuousLinearMap.snd ℝ X Q))
  have hL : Surjective L := by
    rintro ⟨a, b⟩
    obtain ⟨v, hv⟩ := hΓ b
    exact ⟨(a, v), Prod.ext rfl hv⟩
  have hG : Differentiable ℝ (perturbationPathEquation f γ) := by
    unfold perturbationPathEquation
    fun_prop
  have hleft := (hG (e (x, q))).hasFDerivAt.comp (x, q) he
  have hright : HasFDerivAt (f ∘ u) ((fderiv ℝ f (u (x, q))).comp L) (x, q) :=
    (hf (u (x, q))).hasFDerivAt.comp (x, q) hu
  have hs : Surjective ((fderiv ℝ f (u (x, q))).comp L) := hF.comp hL
  rw [← hleft.unique hright] at hs
  simp only [ContinuousLinearMap.coe_comp] at hs
  exact hs.of_comp

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem perturbationPathEquation_hypotheses {f : X × P → Y} {γ : ℝ × Q → P}
    {c : Y} {k : ℕ∞ω} {i : ℤ} (hk : 1 ≤ k) (hf : ContDiff ℝ k f)
    (hγ : ContDiff ℝ k γ)
    (hFred : ∀ z, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm ∧
        ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index = i)
    (htotal : ∀ z, f z = c → Surjective (fderiv ℝ f z))
    (hends : ∀ q, IsRegularParameter f c (γ (0, q)) ∧ IsRegularParameter f c (γ (1, q)))
    (heval : ∀ t q, t ≠ 0 → t ≠ 1 → Surjective (fderiv ℝ (fun q' ↦ γ (t, q')) q))
    (z : (X × ℝ) × Q) (hz : perturbationPathEquation f γ z = c) :
    let T := fderiv ℝ (perturbationPathEquation f γ) z
    let D := T.comp (ContinuousLinearMap.inl ℝ (X × ℝ) Q)
    (D.IsFredholm ∧ D.index = i + 1) ∧ Surjective T := by
  rcases z with ⟨⟨x, t⟩, q⟩
  have hfd := (hf.of_le hk).differentiable (by simp)
  have hγd := (hγ.of_le hk).differentiable (by simp)
  have hGd := ((contDiff_perturbationPathEquation hf hγ).of_le hk).differentiable (by simp)
  have hpart := fderiv_fixedParameter (hGd ((x, t), q))
  have hFred' := hFred (x, γ (t, q)) hz
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [← hpart]
    simpa only [hFred'.2] using isFredholm_index_perturbationPathEquation_slice hfd hγd hFred'.1
  have hEnd (hp : IsRegularParameter f c (γ (t, q))) :
      Surjective (fderiv ℝ (perturbationPathEquation f γ) ((x, t), q)) := by
    have h := isRegularParameter_iff.1 hp x hz
    rw [← fderiv_perturbationPathEquation_state hfd hγd, hpart] at h
    simp only [ContinuousLinearMap.coe_comp] at h
    exact h.of_comp.of_comp
  by_cases h0 : t = 0
  · subst t
    exact hEnd (hends q).1
  by_cases h1 : t = 1
  · subst t
    exact hEnd (hends q).2
  exact surjective_fderiv_pathFamily hfd hγd (htotal _ hz) (heval t q h0 h1)

variable [CompleteSpace Q]

/-- A residual set of parameters in a separable Banach family of paths gives regular path
equations. Away from the endpoints the derivative of path evaluation in the family directions
must be onto. At the endpoints the original fixed-parameter equations must be regular. -/
theorem residual_regular_perturbationPath [SecondCountableTopology ((X × ℝ) × Q)]
    {f : X × P → Y} {γ : ℝ × Q → P} {c : Y} {k : ℕ∞ω} {i : ℤ}
    (hf : ContDiff ℝ k f) (hγ : ContDiff ℝ k γ)
    (hFred : ∀ z, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm ∧
        ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index = i)
    (htotal : ∀ z, f z = c → Surjective (fderiv ℝ f z))
    (hends : ∀ q, IsRegularParameter f c (γ (0, q)) ∧ IsRegularParameter f c (γ (1, q)))
    (heval : ∀ t q, t ≠ 0 → t ≠ 1 → Surjective (fderiv ℝ (fun q' ↦ γ (t, q')) q))
    (hk : ((i + 1).toNat + 1 : ℕ) ≤ k) :
    ∀ᶠ q in residual Q, IsRegularParameter (perturbationPathEquation f γ) c q := by
  have hk₁ : 1 ≤ k := (show (1 : ℕ∞ω) ≤ (((i + 1).toNat + 1 : ℕ) : ℕ∞ω) by simp).trans hk
  have h := perturbationPathEquation_hypotheses hk₁ hf hγ hFred htotal hends heval
  refine TauCeti.mem_residual_setOf_isRegularParameter
    (fun _ _ ↦ (contDiff_perturbationPathEquation hf hγ).contDiffAt)
    (fun z hz ↦ (h z hz).1.1) (fun z hz ↦ (h z hz).2) ?_
  intro z hz
  simpa only [(h z hz).1.2] using hk

/-- The finite-dimensional perturbation of a path obtained by adding `t (1 - t) • q`. -/
@[expose]
def endpointFixedPerturbation (γ : ℝ → P) (tq : ℝ × P) : P :=
  γ tq.1 + (tq.1 * (1 - tq.1)) • tq.2

/-- The endpoint-fixed perturbation is jointly as smooth as the base path. -/
theorem contDiff_endpointFixedPerturbation {γ : ℝ → P} {k : ℕ∞ω} (hγ : ContDiff ℝ k γ) :
    ContDiff ℝ k (endpointFixedPerturbation γ) := by
  unfold endpointFixedPerturbation
  fun_prop

/-- The perturbation leaves the initial endpoint fixed. -/
@[simp]
theorem endpointFixedPerturbation_zero (γ : ℝ → P) (q : P) :
    endpointFixedPerturbation γ (0, q) = γ 0 := by simp [endpointFixedPerturbation]

/-- The perturbation leaves the final endpoint fixed. -/
@[simp]
theorem endpointFixedPerturbation_one (γ : ℝ → P) (q : P) :
    endpointFixedPerturbation γ (1, q) = γ 1 := by simp [endpointFixedPerturbation]

/-- Almost every member of the family `γ(t) + t (1 - t) • q` yields a regular path equation
with the prescribed regular endpoints. Such `q` also form a residual set. -/
theorem generic_endpointFixedPerturbation [CompleteSpace P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology ((X × ℝ) × P)] (μ : Measure P) [IsAddHaarMeasure μ]
    {f : X × P → Y} {γ : ℝ → P} {c : Y} {k : ℕ∞ω} {i : ℤ}
    (hf : ContDiff ℝ k f) (hγ : ContDiff ℝ k γ)
    (hFred : ∀ z, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm ∧
        ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index = i)
    (htotal : ∀ z, f z = c → Surjective (fderiv ℝ f z))
    (h₀ : IsRegularParameter f c (γ 0)) (h₁ : IsRegularParameter f c (γ 1))
    (hk : ((i + 1).toNat + 1 : ℕ) ≤ k) :
    (∀ᵐ q ∂μ, IsRegularParameter (perturbationPathEquation f (endpointFixedPerturbation γ)) c q) ∧
    (∀ᶠ q in residual P,
      IsRegularParameter (perturbationPathEquation f (endpointFixedPerturbation γ)) c q) := by
  have hΓ := contDiff_endpointFixedPerturbation hγ
  have heval t (q : P) (h0 : t ≠ 0) (h1 : t ≠ 1) :
      Surjective (fderiv ℝ (fun q' ↦ endpointFixedPerturbation γ (t, q')) q) := by
    let a : ℝ := t * (1 - t)
    have ha : a ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr h1.symm)
    have hd : HasFDerivAt (fun q' ↦ endpointFixedPerturbation γ (t, q'))
        (a • ContinuousLinearMap.id ℝ P) q := by
      change HasFDerivAt (fun q' : P ↦ γ t + a • q') (a • ContinuousLinearMap.id ℝ P) q
      exact (hasFDerivAt_id (𝕜 := ℝ) q |>.const_smul a).const_add (γ t)
    rw [hd.fderiv]
    intro v
    exact ⟨a⁻¹ • v, by simp [smul_smul, ha]⟩
  have hk₁ : 1 ≤ k := (show (1 : ℕ∞ω) ≤ (((i + 1).toNat + 1 : ℕ) : ℕ∞ω) by simp).trans hk
  have h := perturbationPathEquation_hypotheses hk₁ hf hΓ hFred htotal
    (fun q ↦ by simpa only [endpointFixedPerturbation_zero, endpointFixedPerturbation_one]
      using And.intro h₀ h₁) heval
  exact parametricTransversality μ (contDiff_perturbationPathEquation hf hΓ)
    (fun z hz ↦ (h z hz).1) (fun z hz ↦ (h z hz).2) hk

end JainFirst

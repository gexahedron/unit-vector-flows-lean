module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestClearance
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximalGeometry

/-! A true plane bubble at an original boundary concentration site
has the literal edge clearance as a larger vanishing width even
when it has no represented parent bubble. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

/-- At a boundary site of the filled original level the sphere’s
distance to that edge tends to zero, but is asymptotically larger than
its own width. The positive representative differs only on an initial
finite segment of the original sequence. -/
theorem native_boundary_root_sphere_has_clearance_scale
    {a : ℕ → ℝ} {c : ℕ → ℂ} {e : ℕ → ℝ}
    {p : ℝ × ℝ} {top : Bool}
    (hAnchor : NativeAffineRootAnchor a c e p)
    (hp : p.2 = if top then 1 else 0)
    (hPlane : NativePlaneClearance c e)
    (he : ∀ᶠ n in atTop, e n ≠ 0) :
    ∃ d : ℕ → ℝ, (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n)) ∧
      Tendsto (fun n ↦ |e n| / d n) atTop (𝓝 0) := by
  let d₀ n := cylindricalSphereClearance top (c n)
  have hI : Tendsto (fun n ↦ (c n).im) atTop (𝓝 p.2) := by
    have hh := (Complex.continuous_im.tendsto (Complex.equivRealProdCLM.symm p)).comp hAnchor.1
    have hId : (Complex.equivRealProdCLM.symm p).im = p.2 :=
      congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply p)
    simpa only [Function.comp_def, Complex.sub_im, Complex.ofReal_im, sub_zero, hId] using hh
  have hd₀ : Tendsto d₀ atTop (𝓝 0) := by
    cases top
    · simpa only [d₀,cylindricalSphereClearance,Bool.false_eq_true,ite_false,hp] using hI
    · have hJ := (tendsto_const_nhds (x := (1 : ℝ))).sub hI
      simpa only [d₀,cylindricalSphereClearance,ite_true,hp,sub_self] using hJ
  have hLarge : Tendsto (fun n ↦ d₀ n / |e n|) atTop atTop := by
    cases top
    · simpa [d₀,cylindricalSphereClearance] using hPlane.1
    · simpa [d₀,cylindricalSphereClearance] using hPlane.2
  have hdpos : ∀ᶠ n in atTop, 0 < d₀ n := by
    filter_upwards [hLarge.eventually_ge_atTop (1 : ℝ),he] with n hn hne
    exact (abs_pos.2 hne).trans_le (by simpa only [one_mul] using
      ((le_div_iff₀ (abs_pos.2 hne)).1 hn))
  let d n := if 0 < d₀ n then d₀ n else 1
  have hD : ∀ᶠ n in atTop, d n = d₀ n := hdpos.mono fun n hn ↦ ite_eq_left hn
  refine ⟨d,fun n ↦ ?_,hd₀.congr' (hD.mono fun _ hn ↦ hn.symm),hD,?_⟩
  · dsimp [d]
    split <;> first | assumption | exact one_pos
  · apply (tendsto_inv_atTop_zero.comp hLarge).congr'
    exact hD.mono fun n hn ↦ by
      change (d₀ n / |e n|)⁻¹ = |e n| / d n
      rw [inv_div,hn]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_boundary_root_sphere_has_clearance_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_boundary_root_sphere_has_clearance_scale

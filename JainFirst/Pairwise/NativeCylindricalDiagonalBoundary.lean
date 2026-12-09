module

public import JainFirst.Pairwise.NativePlanarRigidity
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The lower graph gives the actual cylindrical boundary order

For a native strip whose projected image lies above its lower test graph,
the projected Cauchy--Riemann equation forces the real lower-boundary
parameter to be monotone. The normal derivative is taken within the closed
strip, so the native clamping outside its boundary is never differentiated
as if it were a smooth extension. The split equation at the boundary is
derived by continuity from the actual interior equation.
-/

@[expose] public noncomputable section

open Set Filter TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise.NativeCylindricalDiagonal

open Floer NativePlanarProjection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem convex_closed : Convex ℝ closedStrip :=
  (convex_Icc (0 : ℝ) 1).is_linear_preimage (LinearMap.snd ℝ ℝ ℝ).isLinear

private theorem uniqueDiff_closed : UniqueDiffOn ℝ closedStrip := by
  refine uniqueDiffOn_convex convex_closed ⟨((0 : ℝ), (1 / 2 : ℝ)), mem_interior.2
    ⟨openStrip, fun z hz ↦ Ioo_subset_Icc_self hz,
      isOpen_Ioo.preimage continuous_snd, by norm_num⟩⟩

private theorem closure_open : closure openStrip = closedStrip := by
  have ho : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext p; simp
  have hc : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext p; simp
  rw [ho, hc, closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]

/-- The interior projected CR equation extends to the original within
derivative at both closed edges wherever the data are split. -/
theorem closed_projected_cr {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hs : ContDiffOn ℝ 1 g closedStrip) {U : Set ℂ} (hU : IsOpen U)
    (hCR : ∀ z ∈ openStrip, g z ∈ U →
      fderiv ℝ g z (1, 0) + Complex.I * fderiv ℝ g z (0, 1) = 0)
    {z : ℝ × ℝ} (hz : z ∈ closedStrip) (hzU : g z ∈ U) :
    fderivWithin ℝ g closedStrip z (1, 0) +
      Complex.I * fderivWithin ℝ g closedStrip z (0, 1) = 0 := by
  let A := fderivWithin ℝ g closedStrip
  have hA : ContinuousOn A closedStrip :=
    hs.continuousOn_fderivWithin uniqueDiff_closed le_rfl
  have hc : ContinuousOn (fun p ↦ A p (1, 0) + Complex.I * A p (0, 1)) closedStrip :=
    (hA.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hA.clm_apply continuousOn_const))
  have he : EqOn (fun p ↦ A p (1, 0) + Complex.I * A p (0, 1))
      (fun _ ↦ 0) (g ⁻¹' U ∩ openStrip) := by
    intro p hp
    dsimp [A]
    rw [fderivWithin_eq_fderiv (uniqueDiff_closed p (Ioo_subset_Icc_self hp.2))
      ((hs.differentiableOn (by norm_num) p (Ioo_subset_Icc_self hp.2)).differentiableAt
        ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp.2 |> mem_of_superset <|
          fun _ h ↦ Ioo_subset_Icc_self h))]
    exact hCR p hp.2 hp.1
  have htarget : g ⁻¹' U ∩ closedStrip ⊆ closure (g ⁻¹' U ∩ openStrip) := by
    rw [← closure_open]
    exact (hU.preimage hg).inter_closure
  exact he.of_subset_closure (hc.mono inter_subset_right) continuousOn_const
    (fun p hp ↦ ⟨hp.1, Ioo_subset_Icc_self hp.2⟩) htarget ⟨hzU, hz⟩

private theorem lower_hasDeriv {g : ℝ × ℝ → ℂ}
    (hs : ContDiffOn ℝ 1 g closedStrip) (s : ℝ) :
    HasDerivAt (fun r ↦ g (r, 0))
      (fderivWithin ℝ g closedStrip (s, 0) (1, 0)) s := by
  have hd := (hs.differentiableOn (by norm_num) (s, 0) ⟨le_rfl, zero_le_one⟩).hasFDerivWithinAt
  exact hd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
    (show ∀ᶠ r : ℝ in 𝓝 s, (r, 0) ∈ closedStrip from
      Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩)

/-- The exact paper identity at the lower graph, with the original closed
strip derivative and no supplied monotonicity assumption. -/
theorem lower_graph_normal_derivative {g : ℝ × ℝ → ℂ}
    (hs : ContDiffOn ℝ 1 g closedStrip) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ)
    (hb : ∀ s, (g (s, 0)).im = σ (g (s, 0)).re)
    (s : ℝ)
    (hCR : fderivWithin ℝ g closedStrip (s, 0) (1, 0) +
      Complex.I * fderivWithin ℝ g closedStrip (s, 0) (0, 1) = 0) :
    (fderivWithin ℝ g closedStrip (s, 0) (0, 1)).im -
      deriv σ (g (s, 0)).re * (fderivWithin ℝ g closedStrip (s, 0) (0, 1)).re =
      (1 + (deriv σ (g (s, 0)).re) ^ 2) *
        deriv (fun r ↦ (g (r, 0)).re) s := by
  let A := fderivWithin ℝ g closedStrip (s, 0)
  have hx := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (lower_hasDeriv hs s)
  have hy := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (lower_hasDeriv hs s)
  have hcomp := (hσ (g (s, 0)).re).hasDerivAt.comp s hx
  have hfun : (fun r ↦ (g (r, 0)).im) = fun r ↦ σ (g (r, 0)).re := funext hb
  change HasDerivAt (fun r ↦ (g (r, 0)).im) (A (1, 0)).im s at hy
  rw [hfun] at hy
  have htan : (A (1, 0)).im = deriv σ (g (s, 0)).re * (A (1, 0)).re := hy.unique hcomp
  have hre := congrArg Complex.re hCR
  have him := congrArg Complex.im hCR
  change (A (1, 0)).re + (Complex.I * A (0, 1)).re = 0 at hre
  change (A (1, 0)).im + (Complex.I * A (0, 1)).im = 0 at him
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add] at hre him
  change HasDerivAt (fun r ↦ (g (r, 0)).re) (A (1, 0)).re s at hx
  rw [hx.deriv]
  change (A (0, 1)).im - deriv σ (g (s, 0)).re * (A (0, 1)).re =
    (1 + deriv σ (g (s, 0)).re ^ 2) * (A (1, 0)).re
  have hti : (A (0, 1)).im = (A (1, 0)).re := by linarith
  have htr : (A (0, 1)).re = -(deriv σ (g (s, 0)).re * (A (1, 0)).re) := by linarith
  rw [hti, htr]
  ring

/-- The sign of the physical image relative to the lower graph forces
the actual real boundary parameter to be nondecreasing. -/
theorem lower_graph_monotone {g : ℝ × ℝ → ℂ}
    (hs : ContDiffOn ℝ 1 g closedStrip) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ)
    (hb : ∀ s, (g (s, 0)).im = σ (g (s, 0)).re)
    (hside : ∀ z ∈ closedStrip, σ (g z).re ≤ (g z).im)
    (hCR : ∀ s, fderivWithin ℝ g closedStrip (s, 0) (1, 0) +
      Complex.I * fderivWithin ℝ g closedStrip (s, 0) (0, 1) = 0) :
    Monotone (fun s ↦ (g (s, 0)).re) := by
  apply monotone_of_deriv_nonneg
  · intro s
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (lower_hasDeriv hs s)).differentiableAt
  intro s
  let A := fderivWithin ℝ g closedStrip (s, 0)
  let F : ℝ × ℝ → ℝ := fun z ↦ (g z).im - σ (g z).re
  have hmin : IsLocalMinOn F closedStrip (s, 0) := by
    apply IsMinOn.isLocalMinOn
    intro z hz
    dsimp [F]
    rw [hb, sub_self]
    exact sub_nonneg.mpr (hside z hz)
  have hd := (hs.differentiableOn (by norm_num) (s, 0) ⟨le_rfl, zero_le_one⟩).hasFDerivWithinAt
  have hF := (Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt (s, 0) hd).sub
    ((hσ (g (s, 0)).re).hasDerivAt.hasFDerivAt.comp_hasFDerivWithinAt (s, 0)
      (Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt (s, 0) hd))
  have ht : (0, 1) ∈ posTangentConeAt closedStrip (s, 0) := by
    apply mem_posTangentConeAt_of_segment_subset
    exact convex_closed.segment_subset ⟨le_rfl, zero_le_one⟩ (by simp [closedStrip])
  have hn := hmin.hasFDerivWithinAt_nonneg hF ht
  change 0 ≤ (A (0, 1)).im - (A (0, 1)).re * deriv σ (g (s, 0)).re at hn
  rw [mul_comm (A (0, 1)).re] at hn
  dsimp only [A] at hn
  rw [lower_graph_normal_derivative hs hσ hb s (hCR s)] at hn
  exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < 1 + deriv σ (g (s, 0)).re ^ 2)).mp hn

/-- The opposite physical image sign forces the reverse boundary order. -/
theorem lower_graph_antitone {g : ℝ × ℝ → ℂ}
    (hs : ContDiffOn ℝ 1 g closedStrip) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ)
    (hb : ∀ s, (g (s, 0)).im = σ (g (s, 0)).re)
    (hside : ∀ z ∈ closedStrip, (g z).im ≤ σ (g z).re)
    (hCR : ∀ s, fderivWithin ℝ g closedStrip (s, 0) (1, 0) +
      Complex.I * fderivWithin ℝ g closedStrip (s, 0) (0, 1) = 0) :
    Antitone (fun s ↦ (g (s, 0)).re) := by
  apply antitone_of_deriv_nonpos
  · intro s
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (lower_hasDeriv hs s)).differentiableAt
  intro s
  let A := fderivWithin ℝ g closedStrip (s, 0)
  let F : ℝ × ℝ → ℝ := fun z ↦ (g z).im - σ (g z).re
  have hmax : IsLocalMaxOn F closedStrip (s, 0) := by
    apply IsMaxOn.isLocalMaxOn
    intro z hz
    dsimp [F]
    rw [hb, sub_self]
    exact sub_nonpos.mpr (hside z hz)
  have hd := (hs.differentiableOn (by norm_num) (s, 0) ⟨le_rfl, zero_le_one⟩).hasFDerivWithinAt
  have hF := (Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt (s, 0) hd).sub
    ((hσ (g (s, 0)).re).hasDerivAt.hasFDerivAt.comp_hasFDerivWithinAt (s, 0)
      (Complex.reCLM.hasFDerivAt.comp_hasFDerivWithinAt (s, 0) hd))
  have ht : (0, 1) ∈ posTangentConeAt closedStrip (s, 0) := by
    apply mem_posTangentConeAt_of_segment_subset
    exact convex_closed.segment_subset ⟨le_rfl, zero_le_one⟩ (by simp [closedStrip])
  have hn := hmax.hasFDerivWithinAt_nonpos hF ht
  change (A (0, 1)).im - (A (0, 1)).re * deriv σ (g (s, 0)).re ≤ 0 at hn
  rw [mul_comm (A (0, 1)).re] at hn
  dsimp only [A] at hn
  rw [lower_graph_normal_derivative hs hσ hb s (hCR s)] at hn
  by_contra hp
  exact not_lt_of_ge hn (mul_pos (by positivity : 0 < 1 + deriv σ (g (s, 0)).re ^ 2)
    (lt_of_not_ge hp))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The original interior Floer equation gives the real projected CR
identity wherever the actual geometric data preserve the projection. -/
theorem native_projected_cr
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip)
    (hJ : ∀ v : TangentSpace I (stripMap u.map z),
      mvfderiv I π (stripMap u.map z)
        (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z) v) =
        Complex.I * mvfderiv I π (stripMap u.map z) v)
    (hX : mvfderiv I π (stripMap u.map z)
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z.2, x)) (stripMap u.map z)) = 0) :
    fderiv ℝ (π ∘ stripMap u.map) z (1, 0) +
      Complex.I * fderiv ℝ (π ∘ stripMap u.map) z (0, 1) = 0 := by
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z :=
    ((u.smooth.mono (fun _ h ↦ Ioo_subset_Icc_self h)).mdifferentiableOn
      (by simp) z hz).mdifferentiableAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
  have hp : MDifferentiableAt I 𝓘(ℝ, ℂ) π (stripMap u.map z) :=
    π.property.mdifferentiableAt (by simp)
  have he := congrArg (mvfderiv I π (stripMap u.map z)) (u.equation z hz)
  rw [map_add, map_zero, hJ, stripTimeDerivative, map_sub, hX, sub_zero] at he
  have hc := mvfderiv_comp z hp hu
  rw [mvfderiv_eq_fderiv] at hc
  change fderiv ℝ (π ∘ stripMap u.map) z = _ at hc
  rw [hc]
  exact he

/-- Actual cylindrical strips above a lower graph have monotone boundary
coordinate. All differential inputs come from the original native strip. -/
theorem native_lower_graph_monotone
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {U : Set ℂ} (hU : IsOpen U)
    (hGraph : {w : ℂ | w.im = σ w.re} ⊆ U)
    (hb : ∀ a, (π (u.map (a, chordStart))).im = σ (π (u.map (a, chordStart))).re)
    (hside : ∀ p, σ (π (u.map p)).re ≤ (π (u.map p)).im)
    (hJ : ∀ (t : ℝ) (x : M), π x ∈ U → ∀ v : TangentSpace I x,
      mvfderiv I π x (D.complexStructure.tangentEndomorphism (t, x) v) =
        Complex.I * mvfderiv I π x v)
    (hX : ∀ (t : ℝ) (x : M), π x ∈ U →
      mvfderiv I π x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x) = 0) :
    Monotone (fun s ↦ (π (u.map (stripParameter s, chordStart))).re) := by
  let g : ℝ × ℝ → ℂ := π ∘ stripMap u.map
  have hg : Continuous g := π.property.continuous.comp
    (u.map.continuous.comp (continuous_stripParameter.comp continuous_fst |>.prodMk
      ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp continuous_snd)))
  have hs : ContDiffOn ℝ 1 g closedStrip := contMDiffOn_iff_contDiffOn.1
    (π.property.comp_contMDiffOn u.smooth |>.of_le (by simp))
  have hbg : ∀ s, (g (s, 0)).im = σ (g (s, 0)).re := by
    intro s
    simpa [g, stripMap, chordParameter, chordStart] using hb (stripParameter s)
  have hmono := lower_graph_monotone hs hσ hbg
    (fun z _ ↦ hside (stripParameter z.1, chordParameter z.2)) (fun s ↦
      closed_projected_cr hg hs hU
        (fun z hz hzu ↦ native_projected_cr π u hz
          (hJ z.2 (stripMap u.map z) hzu) (hX z.2 (stripMap u.map z) hzu))
        ⟨le_rfl, zero_le_one⟩ (hGraph (hbg s)))
  simpa [g, stripMap, chordParameter, chordStart] using hmono

/-- The reverse boundary order for an actual native strip below its test
graph is likewise derived from the native equation and within derivatives. -/
theorem native_lower_graph_antitone
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output)
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) {U : Set ℂ} (hU : IsOpen U)
    (hGraph : {w : ℂ | w.im = σ w.re} ⊆ U)
    (hb : ∀ a, (π (u.map (a, chordStart))).im = σ (π (u.map (a, chordStart))).re)
    (hside : ∀ p, (π (u.map p)).im ≤ σ (π (u.map p)).re)
    (hJ : ∀ (t : ℝ) (x : M), π x ∈ U → ∀ v : TangentSpace I x,
      mvfderiv I π x (D.complexStructure.tangentEndomorphism (t, x) v) =
        Complex.I * mvfderiv I π x v)
    (hX : ∀ (t : ℝ) (x : M), π x ∈ U →
      mvfderiv I π x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x) = 0) :
    Antitone (fun s ↦ (π (u.map (stripParameter s, chordStart))).re) := by
  let g : ℝ × ℝ → ℂ := π ∘ stripMap u.map
  have hg : Continuous g := π.property.continuous.comp
    (u.map.continuous.comp (continuous_stripParameter.comp continuous_fst |>.prodMk
      ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp continuous_snd)))
  have hs : ContDiffOn ℝ 1 g closedStrip := contMDiffOn_iff_contDiffOn.1
    (π.property.comp_contMDiffOn u.smooth |>.of_le (by simp))
  have hbg : ∀ s, (g (s, 0)).im = σ (g (s, 0)).re := by
    intro s
    simpa [g, stripMap, chordParameter, chordStart] using hb (stripParameter s)
  have hanti := lower_graph_antitone hs hσ hbg
    (fun z _ ↦ hside (stripParameter z.1, chordParameter z.2)) (fun s ↦
      closed_projected_cr hg hs hU
        (fun z hz hzu ↦ native_projected_cr π u hz
          (hJ z.2 (stripMap u.map z) hzu) (hX z.2 (stripMap u.map z) hzu))
        ⟨le_rfl, zero_le_one⟩ (hGraph (hbg s)))
  simpa [g, stripMap, chordParameter, chordStart] using hanti

end JainFirst.Pairwise.NativeCylindricalDiagonal

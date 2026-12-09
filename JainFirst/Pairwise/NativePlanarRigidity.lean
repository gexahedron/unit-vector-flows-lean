module

public import JainFirst.Pairwise.NativePlanarProjection
public import TauCeti.Analysis.Complex.Conformal.Reflection.Principle
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.StripParameterInverse

/-!
# Rigidity of the actual planar fibre of a Floer strip

Boundary uniqueness and the identity principle already formalized in TauCeti
and Mathlib suffice. Analyticity is required only near the distinguished fibre;
the projection need not be holomorphic in the compact central region.
-/

@[expose] public noncomputable section

open Set Filter TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise.NativePlanarRigidity

open Floer NativePlanarBarrier NativePlanarProjection

/-- The identity principle only needs analyticity along the distinguished
fibre, provided one nonempty open part of that fibre is already known. -/
theorem eqOn_of_analytic_fiber
    {f : ℂ → ℂ} (hf : Continuous f) {O : Set ℂ}
    (hO : IsPreconnected O) {c z₀ : ℂ} (hz₀ : z₀ ∈ O)
    (hseed : f =ᶠ[𝓝 z₀] fun _ ↦ c)
    (ha : ∀ z ∈ O, f z = c → AnalyticAt ℂ f z) :
    EqOn f (fun _ ↦ c) O := by
  let S := {z | f =ᶠ[𝓝 z] fun _ ↦ c}
  have ho : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hsub : closure S ∩ O ⊆ S := by
    rintro z ⟨hzS, hzO⟩
    have hz : f z = c := by
      apply (isClosed_eq hf continuous_const).closure_subset_iff.mpr ?_ hzS
      intro w hw
      exact mem_of_mem_nhds hw
    obtain ⟨r, hr, har⟩ := (ha z hzO hz).exists_ball_analyticOnNhd
    obtain ⟨w, hwS, hwz⟩ := Metric.mem_closure_iff.mp hzS r hr
    have hw : w ∈ Metric.ball z r := by simpa [Metric.mem_ball, dist_comm] using hwz
    have he := har.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball z r).isPreconnected hw hwS
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) he
  have hs : O ⊆ S := hO.subset_of_closure_inter_subset ho ⟨z₀, hz₀, hseed⟩ hsub
  intro z hz
  exact mem_of_mem_nhds (hs hz)

/-- A constant lower boundary determines the whole strip when the map is
holomorphic only near that boundary value. In particular no holomorphicity
in the rest of the target, and no Floer unique-continuation theorem, is used. -/
theorem eqOn_closedStrip_of_constant_boundary
    {f : ℂ → ℂ} (hf : Continuous f) {c : ℂ} {W : Set ℂ}
    (hW : IsOpen W) (hc : c ∈ W)
    (hb : ∀ s : ℝ, f s = c)
    (ha : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 → f z ∈ W → AnalyticAt ℂ f z) :
    EqOn f (fun _ ↦ c) (Complex.im ⁻¹' Icc (0 : ℝ) 1) := by
  have h0 : f (0 : ℂ) ∈ W := by
    have hb0 : f (0 : ℂ) = c := by simpa using hb 0
    rwa [hb0]
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (hW.mem_nhds h0))
  let e := min r 1 / 2
  have he : 0 < e := half_pos (lt_min hr zero_lt_one)
  have her : e < r := by dsimp [e]; have := min_le_left r 1; linarith
  have he1 : e < 1 := by dsimp [e]; have := min_le_right r 1; linarith
  have hbW : Metric.ball (0 : ℂ) e ⊆ f ⁻¹' W :=
    (Metric.ball_subset_ball her.le).trans hrW
  have hupper : ∀ z ∈ Metric.ball (0 : ℂ) e, 0 < z.im → z.im < 1 := by
    intro z hz _
    have hn : ‖z‖ < e := by simpa using hz
    exact lt_of_le_of_lt (le_trans (le_abs_self z.im) (Complex.abs_im_le_norm z))
      (hn.trans he1)
  have hzero := TauCeti.eqOn_zero_of_zero_on_real_axis
    (f := fun z ↦ f z - c) Metric.isOpen_ball (convex_ball (0 : ℂ) e).isPreconnected
    (fun z hz ↦ by simpa [Metric.mem_ball, dist_zero_right] using hz)
    (x := 0) (by simpa using he)
    ((hf.sub continuous_const).continuousOn)
    (fun z hz ↦ ((ha z ⟨hz.2, hupper z hz.1 hz.2⟩ (hbW hz.1)).differentiableAt.sub
      (differentiableAt_const c)).differentiableWithinAt)
    (fun z _ hz ↦ by
      have hreal : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hz]
      rw [← hreal, hb, sub_self])
  let z₀ : ℂ := (e / 2 : ℝ) * Complex.I
  have hz₀ball : z₀ ∈ Metric.ball (0 : ℂ) e := by
    simp only [Metric.mem_ball, dist_zero_right, z₀, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos (half_pos he)]
    linarith
  have hz₀im : z₀.im = e / 2 := by simp [z₀]
  have hz₀strip : z₀.im ∈ Ioo (0 : ℝ) 1 := by rw [hz₀im]; constructor <;> linarith
  have hseed : f =ᶠ[𝓝 z₀] fun _ ↦ c := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₀ball,
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz₀strip.1] with z hz hz'
    exact sub_eq_zero.mp (hzero ⟨hz, hz'.le⟩)
  have hinside := eqOn_of_analytic_fiber hf
    (((convex_Ioo (𝕜 := ℝ) 0 1).linear_preimage Complex.imLm).isPreconnected)
    hz₀strip hseed (fun z hz hzc ↦ ha z hz (hzc ▸ hc))
  apply hinside.of_subset_closure hf.continuousOn continuousOn_const
    (preimage_mono Ioo_subset_Icc_self)
  change Complex.im ⁻¹' Icc (0 : ℝ) 1 ⊆ closure (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
  rw [Complex.closure_preimage_im, closure_Ioo zero_ne_one]

/-- Constancy at finite strip coordinates extends to both actual compactified
end faces by the native strip-parameter limits. -/
theorem compactified_eq_of_stripMap_eq
    (u : C(ChordInterval × ChordInterval, ℂ)) {c : ℂ}
    (h : ∀ z, z.im ∈ Icc (0 : ℝ) 1 → complexStripMap u z = c) :
    ∀ p, u p = c := by
  rintro ⟨a, b⟩
  have hs : (fun s : ℝ ↦ u (stripParameter s, b)) = fun _ ↦ c := by
    funext s
    simpa [complexStripMap, stripMap, chordParameter] using h (⟨s, b⟩ : ℂ) b.property
  have hstart : u (chordStart, b) = c := by
    have ht := (u.continuous.tendsto (chordStart, b)).comp
      (stripParameter_tendsto_atBot.prodMk_nhds (tendsto_const_nhds (x := b)))
    change Tendsto (fun s : ℝ ↦ u (stripParameter s, b)) atBot (𝓝 (u (chordStart, b))) at ht
    rw [hs] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hfinish : u (chordFinish, b) = c := by
    have ht := (u.continuous.tendsto (chordFinish, b)).comp
      (stripParameter_tendsto_atTop.prodMk_nhds (tendsto_const_nhds (x := b)))
    change Tendsto (fun s : ℝ ↦ u (stripParameter s, b)) atTop (𝓝 (u (chordFinish, b))) at ht
    rw [hs] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  rcases lt_or_eq_of_le a.property.1 with ha0 | ha0
  · rcases lt_or_eq_of_le a.property.2 with ha1 | ha1
    · have he := congrFun hs (V4.finiteStripParameter a)
      rwa [V4.stripParameter_finiteStripParameter a ⟨ha0, ha1⟩] at he
    · exact (show a = chordFinish from Subtype.ext ha1) ▸ hfinish
  · exact (show a = chordStart from Subtype.ext ha0.symm) ▸ hstart

/-- The native compactified statement: a constant lower side forces the
entire projection into the same fibre. Analyticity is local in the target. -/
theorem compactified_eq_of_constant_boundary
    (u : C(ChordInterval × ChordInterval, ℂ)) {c : ℂ} {W : Set ℂ}
    (hW : IsOpen W) (hc : c ∈ W)
    (hb : ∀ a, u (a, chordStart) = c)
    (ha : ∀ z, z.im ∈ Ioo (0 : ℝ) 1 → complexStripMap u z ∈ W →
      AnalyticAt ℂ (complexStripMap u) z) :
    ∀ p, u p = c := by
  apply compactified_eq_of_stripMap_eq u
  apply eqOn_closedStrip_of_constant_boundary (continuous_complexStripMap u) hW hc
  · intro s
    simpa [complexStripMap, stripMap, chordParameter, chordStart] using hb (stripParameter s)
  · exact ha

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Diagonal-fibre rigidity for the actual native Floer strip. The only
geometric data are a split projection near the fibre and a constant projected
lower boundary; holomorphicity is derived from `Strip.equation`. -/
theorem native_strip_constant_projection
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output)
    {c : ℂ} {W : Set ℂ} (hW : IsOpen W) (hc : c ∈ W)
    (hb : ∀ a, π (u.map (a, chordStart)) = c)
    (hJ : ∀ (t : ℝ) (x : M), π x ∈ W → ∀ v : TangentSpace I x,
      mvfderiv I π x (D.complexStructure.tangentEndomorphism (t, x) v) =
        Complex.I * mvfderiv I π x v)
    (hX : ∀ (t : ℝ) (x : M), π x ∈ W →
      mvfderiv I π x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x) = 0) :
    ∀ p, π (u.map p) = c := by
  exact compactified_eq_of_constant_boundary (projectedMap π u) hW hc hb
    (fun z hz hzW ↦ projectedMap_analyticAt π u hW hJ hX hz hzW)

end JainFirst.Pairwise.NativePlanarRigidity

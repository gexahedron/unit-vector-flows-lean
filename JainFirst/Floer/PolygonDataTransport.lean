module

public import JainFirst.Floer.PolygonCalculus
public import JainFirst.Floer.Cards.ClassInvariantExtension
import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.UnaryStripPerturbations
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Transport of the actual polygon perturbations

Pull back the Hamiltonian one-form and target structure by a marked disc
automorphism. Transport the end charts by its inverse. The pullback equations
use derivatives within the closed disc and apply at the boundary sides.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

namespace DiscAutomorphism

theorem uniqueDiffOn_closedDisc : UniqueDiffOn ℝ closedDisc := by
  apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) (1 : ℝ))
  rw [interior_closedBall _ one_ne_zero]
  exact ⟨0, mem_ball_self one_pos⟩

theorem differentiableWithinAt_closedDisc (f : DiscAutomorphism) {z : ℂ} (hz : z ∈ closedDisc) :
    DifferentiableWithinAt ℝ f.toFun closedDisc z :=
  (f.contDiffOn_closedDisc z hz).differentiableWithinAt (by simp)

/-- Chain rule through a closed-disc reparametrization, including along the boundary. -/
theorem fderivWithin_closedDisc_comp (f g : DiscAutomorphism) {z : ℂ} (hz : z ∈ closedDisc) :
    fderivWithin ℝ (g.toFun ∘ f.toFun) closedDisc z =
      (fderivWithin ℝ g.toFun closedDisc (f.toFun z)).comp (fderivWithin ℝ f.toFun closedDisc z) :=
  fderivWithin_comp z (g.differentiableWithinAt_closedDisc (f.mapsTo_closed hz))
    (f.differentiableWithinAt_closedDisc hz) f.mapsTo_closed (uniqueDiffOn_closedDisc z hz)

/-- The closed-disc derivative sends the boundary tangent into the boundary tangent line. -/
theorem fderivWithin_boundary_tangent (f : DiscAutomorphism) {z : ℂ} (hz : z ∈ discBoundary) :
    ∃ r : ℝ, fderivWithin ℝ f.toFun closedDisc z (Complex.I * z) =
      r • (Complex.I * f.toFun z) := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I) * z
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ : HasDerivAt γ (Complex.I * z) 0 := by
    have h := ((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.mul_const
      Complex.I).cexp.mul_const z
    simpa [γ] using h
  have hγb (t : ℝ) : γ t ∈ discBoundary := by
    rw [mem_sphere_zero_iff_norm]
    change ‖Complex.exp ((t : ℂ) * Complex.I) * z‖ = 1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mem_sphere_zero_iff_norm.mp hz, mul_one]
  let g := f.toFun ∘ γ
  let w := fderivWithin ℝ f.toFun closedDisc z (Complex.I * z)
  have hF := (f.differentiableWithinAt_closedDisc (sphere_subset_closedBall hz)).hasFDerivWithinAt
  have hg : HasDerivAt g w 0 :=
    hF.comp_hasDerivAt_of_eq 0 hγ (Eventually.of_forall fun t ↦ sphere_subset_closedBall (hγb t)) hγ0.symm
  have hr : HasDerivAt (fun t ↦ (g t).re) w.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hg
  have hi : HasDerivAt (fun t ↦ (g t).im) w.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hg
  have hnorm (t : ℝ) : (g t).re * (g t).re + (g t).im * (g t).im = 1 := by
    have ht : ‖g t‖ = 1 := mem_sphere_zero_iff_norm.mp (f.boundary (hγb t))
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, ht, one_pow]
  have hconst := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall hnorm)
  have hzero := ((hr.mul hr).add (hi.mul hi)).unique hconst
  have hg0 : g 0 = f.toFun z := congrArg f.toFun hγ0
  let a := f.toFun z
  have hdot : a.re * w.re + a.im * w.im = 0 := by
    rw [hg0] at hzero
    linear_combination (1 / 2 : ℝ) * hzero
  have hsq := hnorm 0
  rw [hg0] at hsq
  change a.re * a.re + a.im * a.im = 1 at hsq
  refine ⟨w.im * a.re - w.re * a.im, Complex.ext ?_ ?_⟩
  · change w.re = ((w.im * a.re - w.re * a.im) • (Complex.I * a)).re
    simp [Complex.real_smul, Complex.mul_re]
    linear_combination a.re * hdot - w.re * hsq
  · change w.im = ((w.im * a.re - w.re * a.im) • (Complex.I * a)).im
    simp [Complex.real_smul, Complex.mul_im, Complex.mul_re]
    linear_combination a.im * hdot - w.im * hsq

end DiscAutomorphism

namespace StripLikeEnd

variable {n : ℕ} {d e : PolygonDomain n} {i : Fin (n + 1)}

/-- Postcompose an end chart by a marked reparametrization of the whole disc. -/
def transport (a : StripLikeEnd d i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) : StripLikeEnd e i := by
  refine
    { toFun := f.toFun ∘ a.toFun
      smooth := f.contDiffOn_closedDisc.comp a.smooth (fun _ hp ↦ (a.mapsTo_surface hp).1)
      inj := f.inverse.1.injOn.comp a.inj (fun _ hp ↦ (a.mapsTo_surface hp).1)
      boundary := fun p hp ht ↦ f.boundary (a.boundary p hp ht)
      mapsTo_surface := (d.mapsTo_surface_of_punctures f hf).comp a.mapsTo_surface
      mapsTo_interior := fun p hp ↦ f.interior (a.mapsTo_interior p hp)
      conformal := ?_
      tendsTo_puncture := ?_
      neighborhood := ?_ }
  · intro p hp
    have ha : DifferentiableAt ℝ a.toFun p :=
      (a.smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hp)).differentiableAt (by simp)
    have hF := (f.holomorphic.differentiableAt
      (isOpen_ball.mem_nhds (a.mapsTo_interior p hp))).hasDerivAt.hasFDerivAt
    have hd := (hF.restrictScalars ℝ).comp p ha.hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, a.conformal p hp]
    simp [smul_eq_mul, mul_assoc]
  · rw [← hf i]
    refine UniformContinuousOn.comp_tendstoUniformlyOn_eventually ?_
      (fun _ _ ↦ sphere_subset_closedBall (d.puncture_mem_discBoundary i))
      ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous f.continuous)
      a.tendsTo_puncture
    exact (eventually_mem_endHalfStrip (decide (i = 0))).mono fun s hs t ht ↦
      (a.mapsTo_surface (hs t ht)).1
  · have hF : Tendsto f.invFun (𝓝[e.surface] (e.puncture i)) (𝓝[d.surface] (d.puncture i)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · rw [← f.inv_puncture hf i]
        exact ((f.continuous_inv _ (sphere_subset_closedBall (e.puncture_mem_discBoundary i))).mono
          (show e.surface ⊆ closedDisc from fun _ hz ↦ hz.1)).tendsto
      · have hmem : ∀ᶠ z in 𝓝[e.surface] (e.puncture i), z ∈ e.surface := self_mem_nhdsWithin
        exact hmem.mono fun z hz ↦
          e.mapsTo_surface_of_punctures f.symm (f.inv_puncture hf) hz
    filter_upwards [hF.eventually a.neighborhood, self_mem_nhdsWithin] with z hz hze
    obtain ⟨p, hp, h⟩ := hz
    exact ⟨p, hp, (congrArg f.toFun h).trans (f.inverse.2 hze.1)⟩

@[simp] theorem transport_apply (a : StripLikeEnd d i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) (p : ℝ × ℝ) :
    (a.transport f hf).toFun p = f.toFun (a.toFun p) := by
  unfold transport
  rfl

end StripLikeEnd

namespace PolygonData

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : PolygonDomain n}

/-- The Hamiltonian perturbation evaluated as a real-linear form in the source tangent. -/
def hamiltonianForm (D : PolygonData d form) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  D.hamiltonianReal z x • Complex.reCLM + D.hamiltonianImag z x • Complex.imCLM

theorem hamiltonianForm_apply (D : PolygonData d form) (z : ℂ) (x : M) (v : ℂ) :
    D.hamiltonianForm z x v = v.re * D.hamiltonianReal z x + v.im * D.hamiltonianImag z x := by
  simp [hamiltonianForm, smul_eq_mul, mul_comm]

private def pullbackCoefficient (D : PolygonData e form) (f : DiscAutomorphism) (v z : ℂ)
    (x : M) : ℝ := D.hamiltonianForm (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z v)

omit [IsManifold I ∞ M] in
private theorem toTarget_smooth (f : DiscAutomorphism) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℂ).prod I) ∞
      (fun p : ℂ × M ↦ (f.toFun p.1, p.2)) (d.surface ×ˢ univ) := by
  have hf : ContDiffOn ℝ ∞ f.toFun d.surface :=
    f.contDiffOn_closedDisc.mono (fun _ hp ↦ hp.1)
  have hfst : MapsTo (Prod.fst : ℂ × M → ℂ) (d.surface ×ˢ univ) d.surface := fun _ hp ↦ hp.1
  exact (hf.contMDiffOn.comp contMDiffOn_fst hfst).prodMk contMDiffOn_snd

private theorem pullbackCoefficient_smooth (D : PolygonData e form) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ pullbackCoefficient D f v p.1 p.2) (d.surface ×ˢ univ) := by
  let w : ℂ → ℂ := fun z ↦ fderivWithin ℝ f.toFun closedDisc z v
  have hD : ContDiffOn ℝ ∞ w d.surface :=
    ((f.contDiffOn_closedDisc.fderivWithin DiscAutomorphism.uniqueDiffOn_closedDisc
      (m := ∞) (by simp)).clm_apply contDiffOn_const).mono (fun _ hz ↦ hz.1)
  have hfst : MapsTo (Prod.fst : ℂ × M → ℂ) (d.surface ×ˢ univ) d.surface := fun _ hp ↦ hp.1
  have hR : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ (w p.1).re)
      (d.surface ×ˢ univ) :=
    (Complex.reCLM.contDiff.comp_contDiffOn hD).contMDiffOn.comp contMDiffOn_fst hfst
  have hI : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ (w p.1).im)
      (d.surface ×ˢ univ) :=
    (Complex.imCLM.contDiff.comp_contDiffOn hD).contMDiffOn.comp contMDiffOn_fst hfst
  have hmaps : MapsTo (fun p : ℂ × M ↦ (f.toFun p.1, p.2))
      (d.surface ×ˢ univ) (e.surface ×ˢ univ) :=
    fun _ hp ↦ ⟨d.mapsTo_surface_of_punctures f hf hp.1, mem_univ _⟩
  have hRe := D.smoothReal.comp (toTarget_smooth f) hmaps
  have hIm := D.smoothImag.comp (toTarget_smooth f) hmaps
  refine ((hR.mul hRe).add (hI.mul hIm)).congr fun p _ ↦ ?_
  simp [pullbackCoefficient, hamiltonianForm_apply, Function.comp_def, w]

/-- Actual perturbations pulled back by a marked reparametrization. -/
def pullback (D : PolygonData e form) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) : PolygonData d form where
  hamiltonianReal := pullbackCoefficient D f 1
  hamiltonianImag := pullbackCoefficient D f Complex.I
  smoothReal := pullbackCoefficient_smooth D f hf 1
  smoothImag := pullbackCoefficient_smooth D f hf Complex.I
  complexStructure := D.complexStructure ∘ f.toFun
  smoothStructure := D.smoothStructure.comp (toTarget_smooth (d := d) f) (fun _ hp ↦
    ⟨d.mapsTo_surface_of_punctures f hf hp.1, mem_univ _⟩)
  compatible z hz := D.compatible (f.toFun z) (d.mapsTo_surface_of_punctures f hf hz)
  endChart i := (D.endChart i).transport f.symm (f.inv_puncture hf)
  separatedEnds := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨p, hp, hpz⟩ ⟨q, hq, hqz⟩
    have he := f.inverse.2.injOn ((D.endChart i).mapsTo_surface hp).1
      ((D.endChart j).mapsTo_surface hq).1 (hpz.trans hqz.symm)
    exact (Set.disjoint_left.mp (D.separatedEnds hij)) ⟨p, hp, rfl⟩ ⟨q, hq, he.symm⟩

@[simp] theorem pullback_complexStructure (D : PolygonData e form) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (z : ℂ) :
    (D.pullback f hf).complexStructure z = D.complexStructure (f.toFun z) := by
  unfold pullback
  rfl

@[simp] theorem pullback_endChart_apply (D : PolygonData e form) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin (n + 1)) (p : ℝ × ℝ) :
    ((D.pullback f hf).endChart i).toFun p = f.invFun ((D.endChart i).toFun p) := by
  unfold pullback
  exact (D.endChart i).transport_apply f.symm (f.inv_puncture hf) p

/-- The constructed Hamiltonian form is the genuine real-linear pullback. -/
theorem pullback_form_apply (D : PolygonData e form) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (z : ℂ) (x : M) (v : ℂ) :
    (D.pullback f hf).hamiltonianForm z x v =
      D.hamiltonianForm (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z v) := by
  let A := (D.hamiltonianForm (f.toFun z) x).comp (fderivWithin ℝ f.toFun closedDisc z)
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [hamiltonianForm_apply]
  change v.re * A 1 + v.im * A Complex.I = A v
  calc
    _ = A (v.re • (1 : ℂ) + v.im • Complex.I) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg A hv

private theorem pullback_endChart_differential (D : PolygonData e form) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin (n + 1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    let a := (D.pullback f hf).endChart i
    let U := endHalfStrip (decide (i = 0))
    fderivWithin ℝ f.toFun closedDisc (a.toFun p) (fderivWithin ℝ a.toFun U p v) =
      fderivWithin ℝ (D.endChart i).toFun U p v := by
  intro a U
  have hae : MapsTo a.toFun U closedDisc := fun _ hq ↦ (a.mapsTo_surface hq).1
  have hcomp := fderivWithin_comp p (f.differentiableWithinAt_closedDisc (hae hp))
    ((a.smooth p hp).differentiableWithinAt (by simp)) hae (UnaryStrip.uniqueDiffOn_endHalfStrip _ p hp)
  have heq : EqOn (f.toFun ∘ a.toFun) (D.endChart i).toFun U := by
    intro q hq
    change f.toFun (((D.pullback f hf).endChart i).toFun q) = (D.endChart i).toFun q
    rw [pullback_endChart_apply, f.inverse.2 ((D.endChart i).mapsTo_surface hq).1]
  exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℂ ↦ L v)
    (hcomp.symm.trans (fderivWithin_congr' heq hp))

/-- Pullback preserves the Hamiltonian form evaluated in the selected end coordinates. -/
theorem pullback_endChart_form (D : PolygonData e form) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin (n + 1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) (x : M) :
    let a := (D.pullback f hf).endChart i
    let U := endHalfStrip (decide (i = 0))
    (D.pullback f hf).hamiltonianForm (a.toFun p) x (fderivWithin ℝ a.toFun U p v) =
      D.hamiltonianForm ((D.endChart i).toFun p) x (fderivWithin ℝ (D.endChart i).toFun U p v) := by
  dsimp only
  rw [pullback_form_apply, pullback_endChart_differential D f hf i hp v,
    pullback_endChart_apply, f.inverse.2 ((D.endChart i).mapsTo_surface hp).1]

/-- Pullback preserves the target structure evaluated in the selected end coordinates. -/
theorem pullback_endChart_structure (D : PolygonData e form) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin (n + 1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    (D.pullback f hf).complexStructure (((D.pullback f hf).endChart i).toFun p) =
      D.complexStructure ((D.endChart i).toFun p) := by
  rw [pullback_complexStructure, pullback_endChart_apply,
    f.inverse.2 ((D.endChart i).mapsTo_surface hp).1]

/-- A pullback preserving the labelled sides preserves the zero boundary restriction. -/
theorem pullback_zeroBoundary (D : PolygonData e form) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (hsides : ∀ i, MapsTo f.toFun (d.side i) (e.side i))
    (hD : ∀ (i : Fin (n + 1)) (z : ℂ), z ∈ e.side i →
      ∀ x : M, D.hamiltonianForm z x (Complex.I * z) = 0)
    (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.side i) (x : M) :
    (D.pullback f hf).hamiltonianForm z x (Complex.I * z) = 0 := by
  have hboundary : z ∈ discBoundary := by
    obtain ⟨t, _, rfl⟩ := hz
    exact mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I t)
  obtain ⟨r, hr⟩ := f.fderivWithin_boundary_tangent hboundary
  rw [pullback_form_apply, hr, map_smul, hD i (f.toFun z) (hsides i hz) x, smul_zero]

end PolygonData

end JainFirst.Floer

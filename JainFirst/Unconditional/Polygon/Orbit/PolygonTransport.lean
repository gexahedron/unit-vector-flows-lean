module

public import JainFirst.Floer.Polygon
public import JainFirst.NativeInterface.PolygonEndResidual
public import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
public import JainFirst.DiscBoundaryExpansionEmbedding
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.Complex
public import Mathlib.Analysis.Complex.RealDeriv
import all JainFirst.Floer.Polygon

/-!
# Transport of a native polygon along a conformal change of marked domain

Package 1(a) of agent "gate2-orbit". Let `h` be a disc automorphism carrying the punctures of a
domain `e` to those of a domain `d`, the sides of `e` into those of `d`, and suppose the polygon
data on `e` and `d` are equivariant under `h` (Hamiltonian one-forms, target structures in the
interior, end charts on the closed half-strips). Then every native polygon `w` on `d` gives the
native polygon `w ∘ h` on `e` (`polygonTransport`):

* smoothness: `h` is smooth on the closed disc;
* sides and ends: from the hypotheses on `h`;
* equation: `derivative_comp_automorphism` (chain rule and equivariance of the one-forms) and the
  complex linearity of the derivative of `h`;
* finite energy: the energy density is multiplied by `|h'|²`
  (`energyDensity_comp_automorphism`), and the conformal change of variables on the open disc
  (`integrableOn_image_iff_integrableOn_abs_det_fderiv_smul`, `det = normSq h'`).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : PolygonDomain n}

/-- A real-linear map on `ℂ` is the real combination of its values on `1` and `i`. -/
theorem clm_complex_combination {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℂ →L[ℝ] F) (v : ℂ) : A v = v.re • A 1 + v.im • A Complex.I := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

/-- The derivative of the perturbed equation is the real combination of its values on `1`, `i`. -/
theorem derivative_eq_combination (Q : PolygonData d form) (u : ℂ → M) (z v : ℂ) :
    Q.derivative u z v = v.re • Q.derivative u z 1 + v.im • Q.derivative u z Complex.I := by
  simp only [PolygonData.derivative, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    one_smul, zero_smul, sub_zero]
  have hA : mfderiv 𝓘(ℝ, ℂ) I u z v = v.re • mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) +
      v.im • mfderiv 𝓘(ℝ, ℂ) I u z Complex.I :=
    clm_complex_combination (F := E) (mfderiv 𝓘(ℝ, ℂ) I u z) v
  rw [hA, smul_sub, smul_sub]
  abel

/-- The real derivative of a disc automorphism in the interior is complex multiplication. -/
theorem fderiv_automorphism_apply (h : DiscAutomorphism) {z : ℂ} (hz : z ∈ openDisc) (v : ℂ) :
    fderiv ℝ h.toFun z v = deriv h.toFun z * v := by
  have hd : DifferentiableAt ℂ h.toFun z :=
    h.holomorphic.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [hd.hasDerivAt.complexToReal_fderiv.fderiv]
  simp [smul_eq_mul]

/-- A disc automorphism is real differentiable in the interior. -/
theorem differentiableAt_automorphism (h : DiscAutomorphism) {z : ℂ} (hz : z ∈ openDisc) :
    DifferentiableAt ℝ h.toFun z :=
  (h.holomorphic.differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ

/-- **The derivative of a transported map.** -/
theorem derivative_comp_automorphism (Qd : PolygonData d form) (Qe : PolygonData e form)
    (w : ℂ → M) (h : DiscAutomorphism) {z : ℂ} (hz : z ∈ openDisc)
    (hw : MDifferentiableAt 𝓘(ℝ, ℂ) I w (h.toFun z))
    (hH : ∀ x v, Qd.hamiltonianForm (h.toFun z) x (fderiv ℝ h.toFun z v) =
      Qe.hamiltonianForm z x v) (v : ℂ) :
    Qe.derivative (w ∘ h.toFun) z v = Qd.derivative w (h.toFun z) (fderiv ℝ h.toFun z v) := by
  rw [PolygonData.derivative_eq_mfderiv_sub_hamiltonianForm Qe _
      (DiscBoundaryExpansion.openDisc_subset_surface e hz),
    PolygonData.derivative_eq_mfderiv_sub_hamiltonianForm Qd _
      (DiscBoundaryExpansion.openDisc_subset_surface d (h.interior hz))]
  have hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.toFun z :=
    (differentiableAt_automorphism h hz).mdifferentiableAt
  have hcomp : mfderiv 𝓘(ℝ, ℂ) I (w ∘ h.toFun) z v =
      mfderiv 𝓘(ℝ, ℂ) I w (h.toFun z) (fderiv ℝ h.toFun z v) := by
    rw [mfderiv_comp z hw hh, mfderiv_eq_fderiv]
    rfl
  have hfun : (fun x ↦ Qe.hamiltonianForm z x v) =
      (fun x ↦ Qd.hamiltonianForm (h.toFun z) x (fderiv ℝ h.toFun z v)) :=
    funext fun x ↦ (hH x v).symm
  rw [hcomp, hfun]
  rfl

/-- **The energy density of a transported map** is multiplied by `|h'|²`. -/
theorem energyDensity_comp_automorphism (Qd : PolygonData d form) (Qe : PolygonData e form)
    (w : ℂ → M) (h : DiscAutomorphism) {z : ℂ} (hz : z ∈ openDisc)
    (hw : MDifferentiableAt 𝓘(ℝ, ℂ) I w (h.toFun z))
    (hH : ∀ x v, Qd.hamiltonianForm (h.toFun z) x (fderiv ℝ h.toFun z v) =
      Qe.hamiltonianForm z x v) :
    Qe.energyDensity (w ∘ h.toFun) z =
      Complex.normSq (deriv h.toFun z) * Qd.energyDensity w (h.toFun z) := by
  have h1 := derivative_comp_automorphism Qd Qe w h hz hw hH 1
  have hI := derivative_comp_automorphism Qd Qe w h hz hw hH Complex.I
  rw [fderiv_automorphism_apply h hz, derivative_eq_combination Qd w] at h1 hI
  set c := deriv h.toFun z with hc
  have e1 : (c * 1).re = c.re := by simp
  have e2 : (c * 1).im = c.im := by simp
  have e3 : (c * Complex.I).re = -c.im := by simp
  have e4 : (c * Complex.I).im = c.re := by simp
  rw [e1, e2] at h1
  rw [e3, e4] at hI
  unfold PolygonData.energyDensity
  rw [h1, hI]
  simp only [Function.comp_apply]
  simp only [form.eval₂_add_left, form.eval₂_add_right, form.eval₂_smul_left,
    form.eval₂_smul_right, form.eval₂_self, smul_zero, zero_add, add_zero]
  rw [form.eval₂_swap _ (Qd.derivative w (h.toFun z) Complex.I)]
  simp only [smul_eq_mul, Complex.normSq_apply]
  ring

/-- The real determinant of complex multiplication. -/
theorem det_smul_one (c : ℂ) : (c • (1 : ℂ →L[ℝ] ℂ)).det = Complex.normSq c := by
  have hl : ((c • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    ext v
    simp [smul_eq_mul]
  rw [ContinuousLinearMap.det, hl, ← Algebra.norm_apply, Algebra.norm_complex_apply]

/-- A disc automorphism maps the open disc onto itself. -/
theorem image_openDisc_automorphism (h : DiscAutomorphism) : h.toFun '' openDisc = openDisc := by
  refine subset_antisymm (image_subset_iff.mpr h.interior) fun y hy ↦ ?_
  exact ⟨h.invFun y, h.interior_inv hy, h.inverse.2 (ball_subset_closedBall hy)⟩

variable {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(ChordInterval, M)}

/-- **Transport of a native polygon along a conformal change of marked domain.** -/
@[expose] def polygonTransport {Qd : PolygonData d form} {Qe : PolygonData e form}
    (w : Polygon Qd L chord) (h : DiscAutomorphism)
    (hp : ∀ i, h.toFun (e.puncture i) = d.puncture i)
    (hside : ∀ i, MapsTo h.toFun (e.side i) (d.side i))
    (hH : ∀ z ∈ openDisc, ∀ x v, Qd.hamiltonianForm (h.toFun z) x (fderiv ℝ h.toFun z v) =
      Qe.hamiltonianForm z x v)
    (hJ : ∀ z ∈ openDisc, ∀ x, (Qd.complexStructure (h.toFun z)).toEndomorphism x =
      (Qe.complexStructure z).toEndomorphism x)
    (hend : ∀ i (q : ℝ × ℝ), q ∈ endHalfStrip (decide (i = 0)) →
      h.toFun ((Qe.endChart i).toFun q) = (Qd.endChart i).toFun q) :
    Polygon Qe L chord where
  toFun := w.toFun ∘ h.toFun
  smooth := w.smooth.comp (h.contDiffOn_closedDisc.contMDiffOn.mono fun _ hz ↦ hz.1)
    (PolygonDomain.mapsTo_surface_of_punctures h hp)
  onSide i := fun _ hz ↦ w.onSide i (hside i hz)
  equation z hz := by
    have hz' : h.toFun z ∈ openDisc := h.interior hz
    have hw : MDifferentiableAt 𝓘(ℝ, ℂ) I w.toFun (h.toFun z) :=
      (w.smooth.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hz')
        (DiscBoundaryExpansion.openDisc_subset_surface d))).mdifferentiableAt (by simp)
    rw [derivative_comp_automorphism Qd Qe w.toFun h hz hw (hH z hz),
      derivative_comp_automorphism Qd Qe w.toFun h hz hw (hH z hz),
      fderiv_automorphism_apply h hz, fderiv_automorphism_apply h hz,
      derivative_eq_combination Qd w.toFun _ (deriv h.toFun z * Complex.I),
      derivative_eq_combination Qd w.toFun _ (deriv h.toFun z * 1)]
    set c := deriv h.toFun z with hc
    have e1 : (c * 1).re = c.re := by simp
    have e2 : (c * 1).im = c.im := by simp
    have e3 : (c * Complex.I).re = -c.im := by simp
    have e4 : (c * Complex.I).im = c.re := by simp
    rw [e1, e2, e3, e4]
    set p := w.toFun (h.toFun z) with hp
    set A := Qd.derivative w.toFun (h.toFun z) 1 with hA
    set B := Qd.derivative w.toFun (h.toFun z) Complex.I with hB
    have heq : (Qd.complexStructure (h.toFun z)).toEndomorphism p A = B :=
      (w.equation (h.toFun z) hz').symm
    have hsq : (Qd.complexStructure (h.toFun z)).toEndomorphism p B = -A := by
      rw [← heq]
      have h2 := congrArg (fun T ↦ T A)
        ((Qd.complexStructure (h.toFun z)).square_neg p)
      simpa only [ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply] using h2
    change _ = (Qe.complexStructure z).toEndomorphism p _
    rw [← hJ z hz p, map_add, map_smul, map_smul, heq, hsq, smul_neg, neg_smul]
    abel
  finiteEnergy := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
      (fun x hx ↦ (differentiableAt_automorphism h hx).hasFDerivAt.hasFDerivWithinAt)
      (h.inverse.1.injOn.mono ball_subset_closedBall) (Qd.energyDensity w.toFun)).mp
      (by rw [image_openDisc_automorphism h]; exact w.finiteEnergy)
    refine hcov.congr_fun (fun z hz ↦ ?_) measurableSet_ball
    have hz' : h.toFun z ∈ openDisc := h.interior hz
    have hw : MDifferentiableAt 𝓘(ℝ, ℂ) I w.toFun (h.toFun z) :=
      (w.smooth.contMDiffAt (mem_of_superset (isOpen_ball.mem_nhds hz')
        (DiscBoundaryExpansion.openDisc_subset_surface d))).mdifferentiableAt (by simp)
    have hd : DifferentiableAt ℂ h.toFun z :=
      h.holomorphic.differentiableAt (isOpen_ball.mem_nhds hz)
    beta_reduce
    rw [energyDensity_comp_automorphism Qd Qe w.toFun h hz hw (hH z hz),
      hd.hasDerivAt.complexToReal_fderiv.fderiv, det_smul_one,
      abs_of_nonneg (Complex.normSq_nonneg _), smul_eq_mul]
  asymptotic i := by
    have hev : ∀ᶠ s in endFilter (decide (i = 0)), (if decide (i = 0) then s ≤ 0 else 0 ≤ s) := by
      by_cases hi : i = 0
      · simp only [hi, decide_true, endFilter, ↓reduceIte]
        exact eventually_le_atBot 0
      · simp only [hi, decide_false, endFilter, Bool.false_eq_true, ↓reduceIte]
        exact eventually_ge_atTop 0
    refine (w.asymptotic i).congr ?_
    filter_upwards [hev] with s hs t _
    exact congrArg w.toFun (hend i (s, t) ⟨hs, t.property⟩).symm

/-- The transported polygon is the composition. -/
theorem polygonTransport_toFun {Qd : PolygonData d form} {Qe : PolygonData e form}
    (w : Polygon Qd L chord) (h : DiscAutomorphism)
    (hp : ∀ i, h.toFun (e.puncture i) = d.puncture i)
    (hside : ∀ i, MapsTo h.toFun (e.side i) (d.side i))
    (hH : ∀ z ∈ openDisc, ∀ x v, Qd.hamiltonianForm (h.toFun z) x (fderiv ℝ h.toFun z v) =
      Qe.hamiltonianForm z x v)
    (hJ : ∀ z ∈ openDisc, ∀ x, (Qd.complexStructure (h.toFun z)).toEndomorphism x =
      (Qe.complexStructure z).toEndomorphism x)
    (hend : ∀ i (q : ℝ × ℝ), q ∈ endHalfStrip (decide (i = 0)) →
      h.toFun ((Qe.endChart i).toFun q) = (Qd.endChart i).toFun q) :
    (polygonTransport w h hp hside hH hJ hend).toFun = w.toFun ∘ h.toFun :=
  rfl

end JainFirst.Unconditional.Polygon.Orbit

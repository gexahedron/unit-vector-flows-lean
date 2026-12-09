module

public import JainFirst.Native.CompactnessEnergy
public import JainFirst.Unconditional.Extraction.EnergyArea.Assembly
public import JainFirst.Unconditional.Perturbation.LowArity
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Native.CompactnessEnergy

/-!
# Strip data carry no curvature

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8g: the curvature of the perturbation
one-form is `R = (∂_s K(∂_t) − ∂_t K(∂_s) + {K(∂_s), K(∂_t)}) ds∧dt`. On a strip-like end, and by
consistency (§9i, Lemma 9.5) on every thin part, the one-form is the strip datum
`K = H(τ, ·) dτ` for a transverse time coordinate `τ`; there `R = 0`, because
`d(H(τ, ·) dτ) = H'(τ) dτ ∧ dτ = 0` and `{H dτ(∂_s), H dτ(∂_t)} = dτ(∂_s) dτ(∂_t) {H, H} = 0`.

* `curvature_eq_zero_of_neckForm`: the pointwise statement for the actual curvature
  `NativeCompactness.curvature` of a polygon datum whose one-form equals a strip datum near the
  point (any `C²` time coordinate).
* `unary_curvature_eq_zero`: the unary polygon data (`UnaryStrip.polygonData`) are strip data on
  the whole surface, so their curvature vanishes on the open disc.
* `selectedGeometry_uniformCurvatureCost_unary`: hence the uniform curvature cost of the selected
  geometry holds at arity one, for every seed parameter, with constant zero.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}

/-- **Strip data are flat.** If near `z` the perturbation one-form of a polygon datum is
`K = H(τ, ·) dτ` for a time coordinate `τ` that is `C²` at `z`, and `t ↦ H t p` is
differentiable at `τ z`, then the curvature vanishes at `(z, p)`. -/
theorem curvature_eq_zero_of_neckForm {n : ℕ} {d : PolygonDomain n} (P : PolygonData d form)
    {τ : ℂ → ℝ} (Hs : ℝ → M → ℝ) {z : ℂ} (hτ : ContDiffAt ℝ 2 τ z)
    (hK : ∀ᶠ w in 𝓝 z, ∀ x, P.hamiltonianReal w x = fderiv ℝ τ w 1 * Hs (τ w) x ∧
      P.hamiltonianImag w x = fderiv ℝ τ w Complex.I * Hs (τ w) x)
    (p : M) (hH : DifferentiableAt ℝ (fun t ↦ Hs t p) (τ z)) :
    NativeCompactness.curvature P z p = 0 := by
  have hτ1 : DifferentiableAt ℝ τ z := hτ.differentiableAt (by norm_num)
  have hτ2 : DifferentiableAt ℝ (fderiv ℝ τ) z :=
    (hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- the coefficient functions near `z`
  have hR : (fun w ↦ P.hamiltonianReal w p) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ τ w 1 * Hs (τ w) p := hK.mono fun w hw ↦ (hw p).1
  have hI : (fun w ↦ P.hamiltonianImag w p) =ᶠ[𝓝 z]
      fun w ↦ fderiv ℝ τ w Complex.I * Hs (τ w) p := hK.mono fun w hw ↦ (hw p).2
  -- derivative of `w ↦ dτ_w(v) · H(τ w, p)`
  have hderiv (v u : ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ τ w v * Hs (τ w) p) z u =
        fderiv ℝ τ z v * (deriv (fun t ↦ Hs t p) (τ z) * fderiv ℝ τ z u) +
          Hs (τ z) p * fderiv ℝ (fderiv ℝ τ) z u v := by
    have hc : HasFDerivAt (fun w ↦ fderiv ℝ τ w v)
        ((fderiv ℝ τ z).comp (0 : ℂ →L[ℝ] ℂ) + (fderiv ℝ (fderiv ℝ τ) z).flip v) z :=
      hτ2.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
    have hh : HasFDerivAt (fun w ↦ Hs (τ w) p)
        (deriv (fun t ↦ Hs t p) (τ z) • fderiv ℝ τ z) z :=
      hH.hasDerivAt.comp_hasFDerivAt z hτ1.hasFDerivAt
    have hm := hc.mul hh
    rw [show (fun w ↦ fderiv ℝ τ w v * Hs (τ w) p) =
      (fun w ↦ fderiv ℝ τ w v) * (fun w ↦ Hs (τ w) p) from rfl, hm.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
      zero_add, ContinuousLinearMap.flip_apply, smul_eq_mul]
  have hsymm := (hτ.isSymmSndFDerivAt (by simp)) (1 : ℂ) Complex.I
  -- the Poisson term
  have hRz : P.hamiltonianReal z = (fderiv ℝ τ z 1) • Hs (τ z) := by
    funext x
    rw [(hK.self_of_nhds x).1, Pi.smul_apply, smul_eq_mul]
  have hIz : P.hamiltonianImag z = (fderiv ℝ τ z Complex.I) • Hs (τ z) := by
    funext x
    rw [(hK.self_of_nhds x).2, Pi.smul_apply, smul_eq_mul]
  have hpoisson : form.eval₂ p (form.hamiltonianVectorField (P.hamiltonianReal z) p)
      (form.hamiltonianVectorField (P.hamiltonianImag z) p) = 0 := by
    rw [hRz, hIz, SmoothTwoForm.hamiltonianVectorField_const_smul,
      SmoothTwoForm.hamiltonianVectorField_const_smul, SmoothBundleForm.eval₂_smul_left,
      SmoothBundleForm.eval₂_smul_right, SmoothBundleForm.eval₂_self, smul_zero, smul_zero]
  change fderiv ℝ (fun w ↦ P.hamiltonianImag w p) z 1 -
      fderiv ℝ (fun w ↦ P.hamiltonianReal w p) z Complex.I -
      form.eval₂ p (form.hamiltonianVectorField (P.hamiltonianReal z) p)
        (form.hamiltonianVectorField (P.hamiltonianImag z) p) = 0
  rw [hpoisson, hR.fderiv_eq, hI.fderiv_eq, hderiv, hderiv, hsymm]
  ring

/-- **Unary data are flat.** The curvature of the unary polygon datum of a strip datum vanishes
on the open disc. -/
theorem unary_curvature_eq_zero (D : StripData form) (d : PolygonDomain 1) {z : ℂ}
    (hz : z ∈ openDisc) (p : M) :
    NativeCompactness.curvature (UnaryStrip.polygonData D d) z p = 0 := by
  have hzs : z ∈ d.surface := by
    refine ⟨Metric.ball_subset_closedBall hz, ?_⟩
    rintro ⟨i, hi⟩
    have hlt : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have heq : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 (hi ▸ d.puncture_mem_discBoundary i)
    linarith
  refine curvature_eq_zero_of_neckForm (UnaryStrip.polygonData D d)
    (fun t x ↦ D.hamiltonian (t, x)) ((UnaryStrip.unaryTime_contDiffAt d hzs).of_le
      (by simp)) (Eventually.of_forall fun w x ↦ ⟨rfl, rfl⟩) p ?_
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ D.hamiltonian (t, p)) :=
    D.hamiltonian.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  exact (hc.mdifferentiable (by simp) _).differentiableAt

local notation "Λ" => V5.Native.HamiltonianSeedParameters

variable {V E' : Type} [Fintype V] [Fintype E'] (G : Graph V E')
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Uniform curvature cost of the selected geometry at arity one** (every seed parameter):
the curvature vanishes identically on every marked domain, so the bound holds with `C = 0`. -/
theorem selectedGeometry_curvature_unary (a : Λ) (X : Fin 2 → Option V2.Label)
    (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ openDisc) (p : Dart E' → UnitSphere) :
    NativeCompactness.curvature ((Polygon.selectedGeometry G φ a).polygonData 1 X d) z p = 0 := by
  rw [Perturbation.selectedGeometry_unary G φ a X d]
  exact unary_curvature_eq_zero _ d hz p

end JainFirst.Unconditional.Extraction.EnergyArea

module

public import JainFirst.Floer.Polygon
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Curvature-corrected energy for polygons with transverse ends

The compactness target is the following. Fix the arity, closed Lagrangian boundary labels,
transverse corner generators, and coherent smooth perturbations on a compact symplectic
target. The Hamiltonian one-form has compact interior support, the end Hamiltonians vanish,
and the boundary structure is `J₀`. Every energy-bounded sequence of solutions of Fredholm
index at most two should have a strictly increasing subsequence converging to a finite
stable building of polygons, boundary `J₀` discs and interior spheres. Convergence must
preserve the integral labelled class and total energy. The one-dimensional face theorem
also requires regularity in every relevant negative index, forgetful coherence and control
of unstable components. Stable extraction and that geometric face theorem remain open.

This module proves the energy identity for the literal `Floer.PolygonData`, with no
graph, Morse or pearl data. With the convention `ω(X_H,v) = dH(v)`, it is
`E(u) = ∫ u*ω - ∫ R_K`. Compact interior support removes the exterior derivative term.
The statement holds on any finite-dimensional symplectic target, without monotonicity or
compactness. It therefore applies to every compact monotone target and to `(S²)^N`.

The calculation generalizes the proof in `Floer/V5/Native/CompactnessEnergy.lean`.
Neither area/class normalization nor stable extraction is assumed or claimed here.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.NativeCompactness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : Floer.PolygonDomain n} {form : SmoothTwoForm I M}

private theorem openDisc_subset_surface (d : Floer.PolygonDomain n) :
    Floer.openDisc ⊆ d.surface := by
  intro w hw
  refine ⟨ball_subset_closedBall hw, ?_⟩
  rintro ⟨i, hi⟩
  have hlt : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
  have heq : ‖w‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (hi ▸ d.puncture_mem_discBoundary i)
  linarith

/-- Compact interior support of both coefficients, uniformly over target points. -/
def InteriorSupport (D : Floer.PolygonData d form) : Prop :=
  ∃ C : Set ℂ, IsCompact C ∧ C ⊆ Floer.openDisc ∧
    ∀ z ∈ Floer.openDisc, z ∉ C → ∀ p,
      D.hamiltonianReal z p = 0 ∧ D.hamiltonianImag z p = 0

/-- Symplectic area density of the actual map in complex source coordinates. -/
def areaDensity (form : SmoothTwoForm I M) (u : ℂ → M) (z : ℂ) : ℝ :=
  form.eval₂ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))
    (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)

/-- The signed Hamiltonian curvature in the convention `ω(X_H,v) = dH(v)`. -/
def curvature (D : Floer.PolygonData d form) (z : ℂ) (p : M) : ℝ :=
  fderiv ℝ (fun w ↦ D.hamiltonianImag w p) z 1 -
    fderiv ℝ (fun w ↦ D.hamiltonianReal w p) z Complex.I -
    form.eval₂ p (form.hamiltonianVectorField (D.hamiltonianReal z) p)
      (form.hamiltonianVectorField (D.hamiltonianImag z) p)

omit [FiniteDimensional ℝ E] in
private theorem smooth_coefficient (D : Floer.PolygonData d form)
    {z : ℂ} (hz : z ∈ Floer.openDisc) (p : M) :
    MDifferentiableAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ)
      (uncurry D.hamiltonianReal) (z, p) ∧
    MDifferentiableAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ)
      (uncurry D.hamiltonianImag) (z, p) := by
  have hU : Floer.openDisc ×ˢ (univ : Set M) ∈ 𝓝 (z, p) :=
    (isOpen_ball.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  have hsub : Floer.openDisc ×ˢ (univ : Set M) ⊆ d.surface ×ˢ univ :=
    prod_mono (openDisc_subset_surface d) Subset.rfl
  exact ⟨((D.smoothReal.mono hsub).contMDiffAt hU).mdifferentiableAt (by simp),
    ((D.smoothImag.mono hsub).contMDiffAt hU).mdifferentiableAt (by simp)⟩

/-- Pointwise energy is area plus the exterior derivative of `K(u)` minus curvature.
This identity does not require the polygon equation. -/
theorem energyDensity_eq_area_add_exterior_sub_curvature
    (D : Floer.PolygonData d form) (hω : form.IsNondegenerate)
    {u : ℂ → M} {z : ℂ} (hz : z ∈ Floer.openDisc)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z) :
    D.energyDensity u z = areaDensity form u z +
      (fderiv ℝ (fun w ↦ D.hamiltonianImag w (u w)) z 1 -
        fderiv ℝ (fun w ↦ D.hamiltonianReal w (u w)) z Complex.I) -
      curvature D z (u z) := by
  obtain ⟨hs, ht⟩ := smooth_coefficient D hz (u z)
  rw [curvature, fderiv_comp_graph_apply_of_mdifferentiableAt hu ht,
    fderiv_comp_graph_apply_of_mdifferentiableAt hu hs]
  have hsω := hω.eval₂_hamiltonianVectorField (D.hamiltonianReal z) (u z)
    (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)
  have htω : form.eval₂ (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))
      (form.hamiltonianVectorField (D.hamiltonianImag z) (u z)) =
      -mvfderiv I (D.hamiltonianImag z) (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) := by
    rw [SmoothBundleForm.eval₂_swap, hω.eval₂_hamiltonianVectorField]
  simp only [Floer.PolygonData.energyDensity, Floer.PolygonData.derivative,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul,
    sub_zero, areaDensity]
  simp only [← SmoothForm.bilinFormAt_apply, map_sub, LinearMap.sub_apply] at hsω htω ⊢
  rw [hsω, htω]
  ring

private theorem compact_extension {f : ℂ → ℝ} {C : Set ℂ}
    (hf : ContDiffOn ℝ 1 f Floer.openDisc) (hC : IsCompact C)
    (hCsub : C ⊆ Floer.openDisc)
    (hzero : ∀ z ∈ Floer.openDisc, z ∉ C → f z = 0) :
    ∃ q : ℂ → ℝ, ContDiff ℝ 1 q ∧ HasCompactSupport q ∧ tsupport q ⊆ C ∧
      EqOn q f Floer.openDisc := by
  classical
  let q := Floer.openDisc.indicator f
  have hq : ∀ z ∉ C, q z = 0 := by
    intro z hz
    by_cases hu : z ∈ Floer.openDisc
    · simpa [q, hu] using hzero z hu hz
    · simp [q, hu]
  have hsupport : tsupport q ⊆ C :=
    closure_minimal (support_subset_iff'.2 hq) hC.isClosed
  refine ⟨q, contDiff_iff_contDiffAt.2 (fun z ↦ ?_),
    HasCompactSupport.intro hC hq, hsupport, ?_⟩
  · by_cases hz : z ∈ Floer.openDisc
    · exact (hf.contDiffAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by simp [q, hw])
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hCsub (hsupport h)))
  · intro z hz
    simp [q, hz]

/-- Finite geometric energy and compact interior support imply integrability of area
and signed curvature and the exact integrated energy identity. -/
theorem energy_and_curvature_integrable (D : Floer.PolygonData d form)
    (hω : form.IsNondegenerate) (hK : InteriorSupport D) {u : ℂ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface)
    (hE : IntegrableOn (D.energyDensity u) Floer.openDisc) :
    IntegrableOn (areaDensity form u) Floer.openDisc ∧
    IntegrableOn (fun z ↦ curvature D z (u z)) Floer.openDisc ∧
    (∫ z in Floer.openDisc, D.energyDensity u z) =
      (∫ z in Floer.openDisc, areaDensity form u z) -
        ∫ z in Floer.openDisc, curvature D z (u z) := by
  obtain ⟨C, hC, hCsub, hzero⟩ := hK
  have hu' := hu.mono (openDisc_subset_surface d)
  have hcomp : MapsTo (fun w ↦ (w, u w)) Floer.openDisc (d.surface ×ˢ univ) :=
    fun w hw ↦ ⟨openDisc_subset_surface d hw, mem_univ _⟩
  have hs : ContDiffOn ℝ 1 (fun w ↦ D.hamiltonianReal w (u w)) Floer.openDisc :=
    contMDiffOn_iff_contDiffOn.mp
      ((D.smoothReal.comp (contMDiffOn_id.prodMk hu') hcomp).of_le (by simp))
  have ht : ContDiffOn ℝ 1 (fun w ↦ D.hamiltonianImag w (u w)) Floer.openDisc :=
    contMDiffOn_iff_contDiffOn.mp
      ((D.smoothImag.comp (contMDiffOn_id.prodMk hu') hcomp).of_le (by simp))
  obtain ⟨s, hsc, hss, hsC, hsf⟩ := compact_extension hs hC hCsub
    (fun z hz hc ↦ (hzero z hz hc (u z)).1)
  obtain ⟨t, htc, hts, htC, htf⟩ := compact_extension ht hC hCsub
    (fun z hz hc ↦ (hzero z hz hc (u z)).2)
  let dK := fun z ↦ fderiv ℝ t z 1 - fderiv ℝ s z Complex.I
  have hdKi : Integrable dK :=
    (integrable_fderiv_apply_of_hasCompactSupport htc hts 1).sub
      (integrable_fderiv_apply_of_hasCompactSupport hsc hss Complex.I)
  have hdK : ∫ z in Floer.openDisc, dK z = 0 :=
    setIntegral_fderiv_apply_sub_fderiv_apply_eq_zero htc hts (htC.trans hCsub)
      hsc hss (hsC.trans hCsub) 1 Complex.I
  have hpt : ∀ z ∈ Floer.openDisc,
      D.energyDensity u z = areaDensity form u z + dK z - curvature D z (u z) := by
    intro z hz
    have hsEq := (hsf.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv_eq (𝕜 := ℝ)
    have htEq := (htf.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv_eq (𝕜 := ℝ)
    dsimp [dK]
    rw [hsEq, htEq]
    exact energyDensity_eq_area_add_exterior_sub_curvature D hω hz
      ((hu'.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
  have hacont : ContinuousOn (areaDensity form u) Floer.openDisc := by
    have h := (form.isSmoothForm.of_le (by simp)).continuousOn_apply_mfderiv
      isOpen_ball (hu'.of_le (by simp)) (1 : ℂ) Complex.I
    change ContinuousOn (fun z ↦ form.eval₂ (u z)
      (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)) Floer.openDisc
    simpa only [← SmoothBundleForm.eval₂_apply] using h
  have haC : IntegrableOn (areaDensity form u) C :=
    (hacont.mono hCsub).integrableOn_compact hC
  have haout : IntegrableOn (areaDensity form u) (Floer.openDisc \ C) := by
    refine (hE.mono_set sdiff_subset).congr_fun (fun w hw ↦ ?_)
      (isOpen_ball.measurableSet.diff hC.measurableSet)
    have hs₀ : D.hamiltonianReal w = fun _ ↦ 0 :=
      funext fun p ↦ (hzero w hw.1 hw.2 p).1
    have ht₀ : D.hamiltonianImag w = fun _ ↦ 0 :=
      funext fun p ↦ (hzero w hw.1 hw.2 p).2
    simp only [Floer.PolygonData.energyDensity, Floer.PolygonData.derivative, hs₀, ht₀,
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, smul_zero, sub_zero,
      areaDensity]
  have harea : IntegrableOn (areaDensity form u) Floer.openDisc :=
    (haC.union haout).mono_set (fun w hw ↦ by
      by_cases hc : w ∈ C
      · exact Or.inl hc
      · exact Or.inr ⟨hw, hc⟩)
  have hR : IntegrableOn (fun z ↦ curvature D z (u z)) Floer.openDisc :=
    ((harea.add hdKi.integrableOn).sub hE).congr_fun
      (fun z hz ↦ by simp only [Pi.add_apply, Pi.sub_apply, hpt z hz]; ring)
      isOpen_ball.measurableSet
  refine ⟨harea, hR, ?_⟩
  rw [setIntegral_congr_fun isOpen_ball.measurableSet hpt]
  have hi := integral_sub (harea.add hdKi.integrableOn) hR
  simp only [Pi.add_apply] at hi
  rw [hi, integral_add harea hdKi.integrableOn, hdK, add_zero]

/-- The curvature-corrected energy identity for every actual finite-energy polygon. -/
theorem polygon_energy_identity (D : Floer.PolygonData d form)
    (hω : form.IsNondegenerate) (hK : InteriorSupport D)
    {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(Floer.ChordInterval, M)}
    (u : Floer.Polygon D L chord) :
    IntegrableOn (areaDensity form u.toFun) Floer.openDisc ∧
    IntegrableOn (fun z ↦ curvature D z (u.toFun z)) Floer.openDisc ∧
    u.energy = (∫ z in Floer.openDisc, areaDensity form u.toFun z) -
      ∫ z in Floer.openDisc, curvature D z (u.toFun z) :=
  energy_and_curvature_integrable D hω hK u.smooth u.finiteEnergy

omit [FiniteDimensional ℝ E] in
/-- Compatibility makes the actual polygon density nonnegative. -/
theorem polygon_energyDensity_nonneg (D : Floer.PolygonData d form)
    {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(Floer.ChordInterval, M)}
    (u : Floer.Polygon D L chord) {z : ℂ} (hz : z ∈ Floer.openDisc) :
    0 ≤ D.energyDensity u.toFun z := by
  rw [Floer.PolygonData.energyDensity, u.equation z hz]
  by_cases hv : D.derivative u.toFun z 1 = 0
  · simp [hv]
  · exact ((SmoothTwoForm.tames_iff.mp
      ((D.compatible z (openDisc_subset_surface d hz)).tames)) (u.toFun z) _ hv).le

omit [FiniteDimensional ℝ E] in
/-- Every actual polygon has nonnegative geometric energy, also for nonzero interior K. -/
theorem polygon_energy_nonneg (D : Floer.PolygonData d form)
    {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(Floer.ChordInterval, M)}
    (u : Floer.Polygon D L chord) : 0 ≤ u.energy :=
  integral_nonneg_of_ae (ae_restrict_of_forall_mem isOpen_ball.measurableSet
    (fun _ hz ↦ polygon_energyDensity_nonneg D u hz))

end JainFirst.NativeCompactness

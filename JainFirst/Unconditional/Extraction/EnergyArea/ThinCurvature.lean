module

public import JainFirst.Unconditional.Extraction.EnergyArea.NeckCurvature
public import JainFirst.Unconditional.Perturbation.RelativeDensity
public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
public import JainFirst.NativeInterface.V2.ConsecutiveBlockSeparation
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.ConsecutiveBlockSeedFamily

/-!
# The selected geometry is flat on its thin parts

Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §9i, Lemma 9.5 and the discussion after
(8.12): near the boundary faces of the domain moduli the perturbation data are the strip data,
whose curvature vanishes; this is why the curvature integral is bounded uniformly in the domain.

For the selected geometry `Polygon.selectedGeometry G φ a` at a stable arity `n ≥ 2`, the
one-form is the block form `Σ_B β_B · H_B(τ_B, ·) dτ_B` plus the seed family. On the open set
where the mask of one consecutive block `B` is identically `1` (and every other mask `0`), the
block form is the neck form `H_B(τ_B, ·) dτ_B` (`blockHamiltonianForm_eq_neck`) and every seed
term vanishes (`blockSeedHamiltonian_zero_of_unit_mask`). Hence the curvature vanishes there
(`selectedGeometry_curvature_eq_zero_of_plateau`), for every seed parameter. These plateaus are
the thin parts (strip-like necks and ends) of the domain.

This is one ingredient of `UniformCurvatureCost` for the selected geometry; the bound on the
transition annuli and on the seed region is not proved here.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.NativeInterface.V2.MarkedAffineSplice

local notation "Λ" => V5.Native.HamiltonianSeedParameters

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

private theorem openDisc_subset_surface {n : ℕ} (d : PolygonDomain n) : openDisc ⊆ d.surface := by
  intro z hz
  refine ⟨Metric.ball_subset_closedBall hz, ?_⟩
  rintro ⟨i, hi⟩
  have hlt : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have heq : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 (hi ▸ d.puncture_mem_discBoundary i)
  linarith

/-- On a block plateau the one-form of the selected geometry is the neck form of that block, for
every seed parameter. -/
theorem selectedGeometry_form_of_plateau (a : Λ) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) {w : ℂ} (hw : w ∈ d.surface)
    (B : ConsecutiveMarkBlock n)
    (hB : blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d w) = 1)
    (hZero : ∀ C, C ≠ B → blockMask (finiteCoordinate d) C (outputHalfPlaneCoordinate d w) = 0)
    (x : Dart E → UnitSphere) :
    ((Polygon.selectedGeometry G φ a).polygonData n X d).hamiltonianForm w x =
      affineNeckCovector (blockPairData (Polygon.selectedPair G φ) X B).hamiltonian d B.first w
        x := by
  rw [Perturbation.selectedGeometry_form G φ a X d w x, Polygon.selectedBlockGeometry,
    blockFloerGeometry_form d hn _ X _ _ _ hw x,
    blockHamiltonianForm_eq_neck _ X d B w x hB hZero]
  have hseed : blockSeedFamilyHamiltonian (fun r ↦ Polygon.selectedSeed E r a) d w x = 0 := by
    unfold blockSeedFamilyHamiltonian
    exact Finset.sum_eq_zero fun r _ ↦ blockSeedHamiltonian_zero_of_unit_mask r _ d w x B hB
  rw [hseed, add_zero]

/-- **Thin parts are flat.** At a point of the open disc near which one block mask is identically
`1` and every other mask `0`, the curvature of the selected geometry vanishes, for every seed
parameter and every target point. -/
theorem selectedGeometry_curvature_eq_zero_of_plateau (a : Λ) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc)
    (B : ConsecutiveMarkBlock n)
    (hU : ∀ᶠ w in 𝓝 z, blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d w) = 1 ∧
      ∀ C, C ≠ B → blockMask (finiteCoordinate d) C (outputHalfPlaneCoordinate d w) = 0)
    (p : Dart E → UnitSphere) :
    NativeCompactness.curvature ((Polygon.selectedGeometry G φ a).polygonData n X d) z p = 0 := by
  let H := (blockPairData (Polygon.selectedPair G φ) X B).hamiltonian
  have hzs : z ∈ d.surface := openDisc_subset_surface d hz
  have hτ : ContDiffAt ℝ ∞ (affineNeckTime d B.first) z :=
    UnaryStrip.unaryTime_contDiffAt _ (surface_subset_affineNeck d B.first hzs)
  have hD : ∀ᶠ w in 𝓝 z, w ∈ openDisc := Metric.isOpen_ball.mem_nhds hz
  refine curvature_eq_zero_of_neckForm _ (fun t x ↦ H (t, x)) (hτ.of_le (by simp)) ?_ p ?_
  · filter_upwards [hU, hD] with w hw hwD
    intro x
    have hform := selectedGeometry_form_of_plateau G φ a hn X d
      (openDisc_subset_surface d hwD) B hw.1 hw.2 x
    have h1 := congrArg (fun K : ℂ →L[ℝ] ℝ ↦ K 1) hform
    have hI := congrArg (fun K : ℂ →L[ℝ] ℝ ↦ K Complex.I) hform
    simp only [PolygonData.hamiltonianForm_apply, affineNeckCovector, smul_apply,
      smul_eq_mul, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_mul,
      zero_mul, add_zero, zero_add] at h1 hI
    exact ⟨h1.trans (mul_comm _ _), hI.trans (mul_comm _ _)⟩
  · have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ ↦ H (t, p)) :=
      H.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    exact (hc.mdifferentiable (by simp) _).differentiableAt

/-- **Thin parts are flat, plateau form.** Near a point of the open disc where the mask of one
block is identically `1`, the curvature of the selected geometry vanishes (the other masks vanish
there by disjointness of the block supports, `blockMask_eq_zero_of_ne_active`). -/
theorem selectedGeometry_curvature_eq_zero_of_unitMask (a : Λ) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc)
    (B : ConsecutiveMarkBlock n)
    (hU : ∀ᶠ w in 𝓝 z, blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d w) = 1)
    (p : Dart E → UnitSphere) :
    NativeCompactness.curvature ((Polygon.selectedGeometry G φ a).polygonData n X d) z p = 0 := by
  refine selectedGeometry_curvature_eq_zero_of_plateau G φ a hn X d hz B ?_ p
  filter_upwards [hU, Metric.isOpen_ball.mem_nhds hz] with w hw hwD
  refine ⟨hw, fun C hC ↦ blockMask_eq_zero_of_ne_active (coordinate_strictMono d)
    (fun i ↦ outputHalfPlaneCoordinate_ne_mark d (openDisc_subset_surface d hwD) i) hC.symm ?_⟩
  rw [hw]
  exact one_ne_zero

/-- **The arity-one clause of `UniformCurvatureCost` for the selected geometry**, for every seed
parameter: the curvature vanishes on every marked domain, so the majorant `0` works with `C = 0`. -/
theorem selectedGeometry_curvatureCost_unary (a : Λ) (X : Fin 2 → Option V2.Label) :
    ∃ C : ℝ, ∀ d : PolygonDomain 1,
      ∃ g : ℂ → ℝ, MeasureTheory.IntegrableOn g openDisc ∧
        (∫ z in openDisc, g z) ≤ C ∧ ∀ z ∈ openDisc, ∀ p : Dart E → UnitSphere,
          |NativeCompactness.curvature ((Polygon.selectedGeometry G φ a).polygonData 1 X d) z p| ≤
            g z := by
  refine ⟨0, fun d ↦ ⟨0, MeasureTheory.integrableOn_zero, by simp, fun z hz p ↦ ?_⟩⟩
  rw [selectedGeometry_curvature_unary G φ a X d hz p, abs_zero]
  rfl

end JainFirst.Unconditional.Extraction.EnergyArea

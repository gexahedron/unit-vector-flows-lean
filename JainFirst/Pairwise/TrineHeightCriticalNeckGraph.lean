module

public import JainFirst.Pairwise.TrineHeightCriticalNeckEstimate
public import JainFirst.BubbleAnnulusGraph
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryEuclidean
import all JainFirst.CompactnessG3cBoundaryRemoval
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Closed boundary-neck control for source-dependent structures

The actual source graph turns a source-dependent Cauchy--Riemann equation
into a fixed equation on the product. Its boundary is the linear product
of the real axis with the original Lagrangian. The graph Dirichlet energy
retains the source-area term; the image estimate controls the original
target map on every closed middle half-annulus.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Real Set Topology TauCeti
open scoped OnePoint InnerProductSpace

namespace JainFirst.StripCompactness

open JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The source graph preserves the adapted linear boundary. -/
theorem graphStructure_zero_boundary_orthogonal
    {L : Submodule ℝ V} {J : ℂ × V → V →L[ℝ] V}
    {q : WithLp 2 (ℂ × V)}
    (hJ : ∀ v ∈ L, ∀ w ∈ L, ⟪v, J q.ofLp w⟫_ℝ = 0)
    {v w : WithLp 2 (ℂ × V)} (hv : v ∈ graphBoundary L) (hw : w ∈ graphBoundary L) :
    ⟪v, TauCeti.Floer.graphStructure J 0 q w⟫_ℝ = 0 := by
  obtain ⟨hv₁, hv₂⟩ := mem_graphBoundary.1 hv
  obtain ⟨hw₁, hw₂⟩ := mem_graphBoundary.1 hw
  simp only [TauCeti.Floer.graphStructure_apply, Pi.zero_apply, zero_apply,
    sub_zero, add_zero, WithLp.prod_inner_apply]
  change ⟪v.fst, I * w.fst⟫_ℝ + ⟪v.snd, J q.ofLp w.snd⟫_ℝ = 0
  rw [hJ v.snd hv₂ w.snd hw₂]
  simp [Complex.inner, Complex.mul_re, Complex.mul_im, hv₁, hw₁]

omit [FiniteDimensional ℝ V] in
/-- The actual graph boundary is isotropic for the product form. -/
theorem bubbleGraphForm_graphBoundary_zero
    {ω : SymplecticForm V} {L : Submodule ℝ V}
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0)
    {v w : WithLp 2 (ℂ × V)} (hv : v ∈ graphBoundary L) (hw : w ∈ graphBoundary L) :
    bubbleGraphForm ω v w = 0 := by
  obtain ⟨hv₁, hv₂⟩ := mem_graphBoundary.1 hv
  obtain ⟨hw₁, hw₂⟩ := mem_graphBoundary.1 hw
  rw [bubbleGraphForm_apply, hLω v.snd hv₂ w.snd hw₂]
  simp [stdComplexSymplecticForm_apply, hv₁, hw₁]

/-- Source-dependent closed-half-annulus oscillation, uniformly along a
converging family. The graph's source area is present in the threshold
and in the final bound. The compact-image assumption is explicit. -/
theorem exists_uniform_sourceDependent_halfAnnulus_oscillation
    {J : OnePoint ℕ → ℂ × V → V →L[ℝ] V}
    {W : Set (ℂ × V)} {D : Set ℂ} {K : Set V} {L : Submodule ℝ V}
    (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hconv : ∀ q ∈ D ×ˢ K,
      TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ J n) (J ∞) atTop q)
    (hJsq : ∀ p, ∀ q ∈ D ×ˢ K, ∀ v, J p q (J p q v) = -v)
    (hJL : ∀ p, ∀ q ∈ W, q.1.im = 0 → q.2 ∈ L →
      ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p q w⟫_ℝ = 0) :
    ∃ δ > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃ω : SymplecticForm V⦄
      ⦃O : Set ℂ⦄ ⦃z₀ : ℂ⦄ ⦃a b c M : ℝ⦄,
      0 < a → 0 < c → c ≤ 1 → 1 ≤ M → z₀.im = 0 → IsOpen O →
      {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} ⊆ O →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ O) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderivWithin ℝ u boundaryHalfPlane z I =
          J p (z, u z) (fderivWithin ℝ u boundaryHalfPlane z 1)) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
        c * ‖v‖ ^ 2 ≤ ω v (J p (z, u z) v)) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        ‖J p (z, u z)‖ ≤ M) →
      (∀ v ∈ L, ∀ w ∈ L, ω v w = 0) →
      (∀ z ∈ O, z.im = 0 → u z ∈ L) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, z ∈ D ∧ u z ∈ K) →
      (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        (1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2)) < δ →
      ∀ ⦃r₁ r₂ : ℝ⦄, 2 * a ≤ r₁ → 3 * r₂ ≤ 2 * b →
      ∀ w₁ ∈ {z : ℂ | 0 ≤ z.im ∧ r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂},
      ∀ w₂ ∈ {z : ℂ | 0 ≤ z.im ∧ r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂},
        ‖u w₁ - u w₂‖ ≤
          (1 + M) * (π + 1 / (c / boundaryPunctureEnergyConstant (bubbleGraphForm ω) M)) *
            √(2048 * (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
              (1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2)) / π) *
            ((2 * a / r₁) ^ (c / boundaryPunctureEnergyConstant (bubbleGraphForm ω) M) +
              (3 * r₂ / (2 * b)) ^ (c / boundaryPunctureEnergyConstant (bubbleGraphForm ω) M)) := by
  let Q : Set (WithLp 2 (ℂ × V)) := WithLp.ofLp ⁻¹' (D ×ˢ K)
  have hQ : IsCompact Q :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).toHomeomorph.isCompact_preimage.2 (hD.prod hK)
  have hGconv (q : WithLp 2 (ℂ × V)) (hq : q ∈ Q) :
      TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ TauCeti.Floer.graphStructure (J n) 0)
        (TauCeti.Floer.graphStructure (J ∞) 0) atTop q :=
    tendstoContDiffAt_graphStructure (X := fun _ ↦ 0) hW hJ (fun _ ↦ contDiffOn_const) (hDKW hq)
      (hconv q.ofLp hq) contDiffAt_const.tendstoContDiffAt_const
  obtain ⟨δ, hδ, hneck⟩ := exists_uniform_halfAnnulus_oscillation_of_tendstoContDiffAt
    (L := graphBoundary L) (hW.preimage (WithLp.prod_continuous_ofLp 2 ℂ V))
    (fun p ↦ TauCeti.Floer.contDiffOn_graphStructure (hJ p) contDiffOn_const) hQ
    (preimage_mono hDKW) hGconv
    (fun p q hq v ↦ TauCeti.Floer.graphStructure_graphStructure (hJsq p _ hq) v)
    (fun p q hq v hv w hw ↦ graphStructure_zero_boundary_orthogonal
      (hJL p q.ofLp hq.2 (mem_graphBoundary.1 hq.1).1 (mem_graphBoundary.1 hq.1).2) hv hw)
  refine ⟨δ, hδ, ?_⟩
  intro p u ω O z₀ a b c M ha hc hc1 hM hz₀ hO hSO hu hCR htame hJM hLω huL huK hE
    r₁ r₂ h₁ h₂ w₁ hw₁ w₂ hw₂
  let U : ℂ → WithLp 2 (ℂ × V) := fun z ↦ WithLp.toLp 2 (z, u z)
  let S := {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  have hdu (z : ℂ) (hz : z ∈ S) : DifferentiableWithinAt ℝ u boundaryHalfPlane z :=
    (differentiableWithinAt_inter (hO.mem_nhds (hSO hz))).1
      ((hu.differentiableOn (by norm_num)) z ⟨hz.1, hSO hz⟩)
  have hdU (z : ℂ) (hz : z ∈ S) (v : ℂ) :
      fderivWithin ℝ U boundaryHalfPlane z v =
        WithLp.toLp 2 (v, fderivWithin ℝ u boundaryHalfPlane z v) :=
    fderivWithin_graph_apply' ((uniqueDiffOn_setOfPred_le_im 0) z hz.1) (hdu z hz) v
  have hnorm (z : ℂ) (hz : z ∈ S) :
      ‖fderivWithin ℝ U boundaryHalfPlane z 1‖ ^ 2 =
        1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2 := by
    rw [hdU z hz, WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hS : MeasurableSet S :=
    ((isClosed_le continuous_const continuous_im).inter
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))).measurableSet
  have hint : (∫ z in S, ‖fderivWithin ℝ U boundaryHalfPlane z 1‖ ^ 2) =
      ∫ z in S, (1 + ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) :=
    setIntegral_congr_fun hS hnorm
  have h := hneck (p := p) (u := U) (ω := bubbleGraphForm ω)
    ha hc hz₀ hO hSO
    (WithLp.contDiff_toLp.comp_contDiffOn (contDiffOn_id.prodMk hu))
    (fun z hz ↦ by
      rw [hdU z hz I, hdU z hz 1, TauCeti.Floer.graphStructure_apply]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, mul_one]
      change WithLp.toLp 2 (I, fderivWithin ℝ u boundaryHalfPlane z I) =
        WithLp.toLp 2 (I, J p (z, u z) (fderivWithin ℝ u boundaryHalfPlane z 1 - 0) + 0)
      rw [sub_zero, add_zero, hCR z hz])
    (fun z hz ↦ bubbleGraphForm_tame hc1 (htame z hz))
    (fun z hz ↦ graphStructure_zero_norm_le hM (hJM z hz))
    (fun v hv w hw ↦ bubbleGraphForm_graphBoundary_zero hLω hv hw)
    (fun z hz hz0 ↦ mem_graphBoundary.2 ⟨by simpa [U] using hz0, by simpa [U] using huL z hz hz0⟩)
    huK (by rwa [hint]) h₁ h₂ w₁ hw₁ w₂ hw₂
  rw [hint] at h
  exact (WithLp.norm_snd_le (x := U w₁ - U w₂)).trans h

end JainFirst.StripCompactness

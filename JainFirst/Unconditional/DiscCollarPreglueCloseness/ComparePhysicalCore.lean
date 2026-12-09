module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.CompareCore

/-! The inverse of the actual rescaled chart covers every point in the
physical insertion core, not only a selected family of source parameters. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem physicalInsertionCore_readback (upper : Bool) (s : ℝ) {ε R : ℝ}
    (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (hR : ‖sideCoordinate upper s p‖ ≤ ε * R) :
    ∃ z ∈ upperHalfPlane ∩ closedBall (0 : ℂ) R, rescaledPoint upper s ε z = p := by
  let z : ℂ := ⟨(sideCoordinate upper s p).re / ε, (sideCoordinate upper s p).im / ε⟩
  have hRe : ε * z.re = (sideCoordinate upper s p).re := by
    change ε * ((sideCoordinate upper s p).re / ε) = _
    field_simp
  have hIm : ε * z.im = (sideCoordinate upper s p).im := by
    change ε * ((sideCoordinate upper s p).im / ε) = _
    field_simp
  have hP : rescaledPoint upper s ε z = p := by
    rw [sideCoordinate_re] at hRe
    rw [sideCoordinate_im] at hIm
    apply Prod.ext
    · cases upper <;> simp only [rescaledPoint, Bool.false_eq_true, ite_false, ite_true] at hRe ⊢ <;> linarith
    · cases upper <;> simp only [rescaledPoint, Bool.false_eq_true, ite_false, ite_true] at hIm ⊢ <;> linarith
  have hn : ‖sideCoordinate upper s p‖ = ε * ‖z‖ := by
    rw [← hP, sideCoordinate_rescaledPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hhp := sideCoordinate_mem_halfPlane upper s hp
  change 0 ≤ (sideCoordinate upper s p).im at hhp
  exact ⟨z, ⟨div_nonneg hhp hε.le, mem_closedBall_zero_iff.2
    ((mul_le_mul_iff_right₀ hε).1 (by rwa [← hn]))⟩, hP⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁}
  {upper : Bool}

theorem nativePhysicalCoreCompare
    (hω : form.IsSymplectic) (d : AttachedDisc x upper) (u : ℕ → Strip D x x)
    (s : ℝ) {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hActual : TendstoLocallyUniformlyOn
      (fun n z ↦ (u n).complexMap (boundaryAffine upper s (ε n) z))
      (fun z ↦ d.disc ((d.mark : ℂ) * standardCayley z)) atTop upperHalfPlane) (R : ℝ) :
    ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p ∈ closedStrip,
      ‖sideCoordinate upper s p‖ ≤ ε n * R →
      dist (stripMap (u n).map p) (physicalMap d s (ε n) p) < η := by
  intro η hη
  filter_upwards [nativeRescaledCoreCompare hω d u s hε hε₀ hActual R η hη] with n hn p hp hr
  obtain ⟨z,hz,hzP⟩ := physicalInsertionCore_readback upper s (hε n) hp hr
  have hc := hn z hz
  rw [hzP, compactifiedMap_stripMap hω.isNondegenerate d s (hε n) hp] at hc
  exact hc

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.physicalInsertionCore_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.physicalInsertionCore_readback

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePhysicalCoreCompare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePhysicalCoreCompare

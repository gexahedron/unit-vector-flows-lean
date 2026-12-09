module

public import JainFirst.Pairwise.CobordismFixedBoundaryPlanarFreeVisit
public import JainFirst.Pairwise.NativePlanarRigidity

/-! The projected actual strip equation supplies the analyticity used for an
off-test-graph visit. Closed-strip constancy would force the same original
compactified values at both end faces. -/

@[expose] public noncomputable section

open Set Filter TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise

open Floer NativePlanarBarrier NativePlanarProjection NativePlanarRigidity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- A central window visited by an original strip with distinct projected
compactified ends is also visited off the whole test graph, provided the
data preserve the planar equation near that graph. -/
theorem cobordismFixedBoundary_nativeStrip_planarVisit_off_heightGraph
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output)
    (σ : ℝ → ℝ) {U W : Set ℂ} (hU : IsOpen U) (hW : IsOpen W)
    (hGraph : {w : ℂ | w.im = σ w.re} ⊆ U)
    (hJ : ∀ (t : ℝ) (x : M), π x ∈ U → ∀ v : TangentSpace I x,
      mvfderiv I π x (D.complexStructure.tangentEndomorphism (t, x) v) =
        Complex.I * mvfderiv I π x v)
    (hX : ∀ (t : ℝ) (x : M), π x ∈ U →
      mvfderiv I π x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x) = 0)
    (hDistinct : π (u.map (chordStart, chordFinish)) ≠ π (u.map (chordFinish, chordFinish)))
    (hHit : ∃ z ∈ openStrip, π (stripMap u.map z) ∈ W) :
    ∃ z ∈ openStrip, π (stripMap u.map z) ∈ W ∧
      (π (stripMap u.map z)).im ≠ σ (π (stripMap u.map z)).re := by
  let O : Set ℂ := Complex.im ⁻¹' Ioo (0 : ℝ) 1
  let v := projectedMap π u
  let f := complexStripMap v
  have hf : Continuous f := continuous_complexStripMap v
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_im
  have hconn : IsPreconnected O :=
    ((convex_Ioo (𝕜 := ℝ) 0 1).linear_preimage Complex.imLm).isPreconnected
  have hhit' : ∃ z ∈ O, f z ∈ W := by
    obtain ⟨z, hz, hw⟩ := hHit
    exact ⟨⟨z.1, z.2⟩, hz, hw⟩
  have hdiff : ∃ a ∈ O, ∃ b ∈ O, f a ≠ f b := by
    by_contra he
    push Not at he
    obtain ⟨a, ha, _⟩ := hhit'
    have hc : EqOn f (fun _ ↦ f a) O := fun b hb ↦ (he a ha b hb).symm
    have hc' : EqOn f (fun _ ↦ f a) (Complex.im ⁻¹' Icc (0 : ℝ) 1) := by
      apply hc.of_subset_closure hf.continuousOn continuousOn_const
        (preimage_mono Ioo_subset_Icc_self)
      change Complex.im ⁻¹' Icc (0 : ℝ) 1 ⊆ closure (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
      rw [Complex.closure_preimage_im, closure_Ioo zero_ne_one]
    have hret := compactified_eq_of_stripMap_eq v hc'
    exact hDistinct ((hret (chordStart, chordFinish)).trans (hret (chordFinish, chordFinish)).symm)
  obtain ⟨z, hz, hw, hnot⟩ := cobordismFixedBoundary_exists_planarVisit_off_heightGraph
    hO hconn hf.continuousOn hW σ hhit' hdiff
    (fun z hz hg ↦ projectedMap_analyticAt π u hU hJ hX hz (hGraph hg))
  exact ⟨(z.re, z.im), hz, hw, hnot⟩

end JainFirst.Pairwise

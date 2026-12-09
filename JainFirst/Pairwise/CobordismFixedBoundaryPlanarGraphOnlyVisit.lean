module

public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingFreeVisit
public import JainFirst.Pairwise.CobordismFixedBoundaryPlanarFreeVisitActual

/-! A planar free visit needs exact splitting on the graph itself,
not on a common open neighborhood of that graph. -/

public noncomputable section

open Set Filter TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- Under failure of the desired free visit, the open preimage of the window
lies wholly on the graph. Pointwise complex differentiability on the graph
then supplies analyticity on that open preimage. -/
theorem cobordismFixedBoundary_exists_planarVisit_off_heightGraph_of_graphDifferentiable
    {f : ℂ → ℂ} {O W : Set ℂ} (hO : IsOpen O) (hconn : IsPreconnected O)
    (hf : ContinuousOn f O) (hW : IsOpen W) (σ : ℝ → ℝ)
    (hHit : ∃ z ∈ O, f z ∈ W) (hDifferent : ∃ a ∈ O, ∃ b ∈ O, f a ≠ f b)
    (hD : ∀ z ∈ O, (f z).im = σ (f z).re → DifferentiableAt ℂ f z) :
    ∃ z ∈ O, f z ∈ W ∧ (f z).im ≠ σ (f z).re := by
  by_contra hNo
  push Not at hNo
  obtain ⟨z, hz, hzW⟩ := hHit
  let V := O ∩ f ⁻¹' W
  have hV : IsOpen V := hf.isOpen_inter_preimage hO hW
  have hd : DifferentiableOn ℂ f V := fun w hw ↦
    (hD w hw.1 (hNo w hw.1 hw.2)).differentiableWithinAt
  have hnotConst : ∃ a ∈ O, f a ≠ f z := by
    obtain ⟨a, ha, b, hb, hab⟩ := hDifferent
    by_cases he : f a = f z
    · exact ⟨b, hb, fun hbz ↦ hab (he.trans hbz.symm)⟩
    · exact ⟨a, ha, he⟩
  have him := PlanarBarrier.image_mem_nhds_of_analytic_fiber_on hO hconn hf
    (show f z ∈ f '' O from ⟨z,hz,rfl⟩) hnotConst
    (fun a ha he ↦ hd.analyticAt (hV.mem_nhds ⟨ha, show f a ∈ W by rwa [he]⟩))
  apply cobordismFixedBoundary_heightGraph_not_mem_nhds σ (f z)
  refine mem_of_superset (inter_mem him (hW.mem_nhds hzW)) ?_
  rintro w ⟨⟨a, ha, rfl⟩, hw⟩
  exact hNo a ha hw

open Floer NativePlanarBarrier NativePlanarProjection NativePlanarRigidity

section Actual

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Actual native projected strips with distinct projected ends hit the given
central window off the graph assuming only the exact planar equation on the
graph itself. There is no common open splitting neighborhood premise. -/
theorem cobordismFixedBoundary_nativeStrip_planarVisit_off_heightGraph_of_graphSplit
    (π : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (u : Strip D input output)
    (σ : ℝ → ℝ) {W : Set ℂ} (hW : IsOpen W)
    (hJ : ∀ (t : ℝ) (x : M), (π x).im = σ (π x).re → ∀ v : TangentSpace I x,
      mvfderiv I π x (D.complexStructure.tangentEndomorphism (t, x) v) =
        Complex.I * mvfderiv I π x v)
    (hX : ∀ (t : ℝ) (x : M), (π x).im = σ (π x).re →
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
  have hh : ∃ z ∈ O, f z ∈ W := by
    obtain ⟨z,hz,hw⟩ := hHit
    exact ⟨⟨z.1,z.2⟩,hz,hw⟩
  have hdiff : ∃ a ∈ O, ∃ b ∈ O, f a ≠ f b := by
    by_contra he
    push Not at he
    obtain ⟨a,ha,_⟩ := hh
    have hc : EqOn f (fun _ ↦ f a) O := fun b hb ↦ (he a ha b hb).symm
    have hc' : EqOn f (fun _ ↦ f a) (Complex.im ⁻¹' Icc (0 : ℝ) 1) := by
      apply hc.of_subset_closure hf.continuousOn continuousOn_const
        (preimage_mono Ioo_subset_Icc_self)
      change Complex.im ⁻¹' Icc (0 : ℝ) 1 ⊆ closure (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
      rw [Complex.closure_preimage_im, closure_Ioo zero_ne_one]
    have hret := compactified_eq_of_stripMap_eq v hc'
    exact hDistinct ((hret (chordStart,chordFinish)).trans (hret (chordFinish,chordFinish)).symm)
  obtain ⟨z,hz,hw,hnot⟩ :=
    cobordismFixedBoundary_exists_planarVisit_off_heightGraph_of_graphDifferentiable
      hO hconn hf.continuousOn hW σ hh hdiff
      (fun z hz hg ↦ projectedMap_differentiableAt π u hz
        (hJ z.im (stripMap u.map (z.re,z.im)) hg)
        (hX z.im (stripMap u.map (z.re,z.im)) hg))
  exact ⟨(z.re,z.im),hz,hw,hnot⟩

end Actual
end JainFirst.Pairwise

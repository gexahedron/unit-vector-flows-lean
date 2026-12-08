module

public import JainFirst.Unconditional.CrossBlock.Compactness.SphereRemoval
public import JainFirst.Unconditional.CrossBlock.Compactness.PunctureLimit
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentEstimate

/-! A finite-area comparable interior limit is allowed to be punctured at
the collapsed inner origin. The isolated point and infinity are both
removed genuinely, retaining the map and its exact native area. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "P" => ({0} : Set ℂ)ᶜ

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M}

/-- A genuine finite-area punctured-plane solution fills on both sides
of the comparable neck. The source at the collapsed inner scale
remains exactly the zero coordinate, and all actual limiting values
away from it are unchanged. -/
theorem exists_interior_comparable_sphere_of_punctured_limit
    (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {u : ℂ → M} (hu : ContMDiffOn IC I ∞ u P) (huK : MapsTo u P K)
    (hCR : ∀ z ∈ P, mfderiv IC I u z Complex.I = J (u z) (mfderiv IC I u z (1 : ℂ)))
    (hInt : IntegrableOn (boundaryAreaDensity form u univ) P)
    (hPos : 0 < ∫ z in P, boundaryAreaDensity form u univ z) :
    ∃ s : HolomorphicSphere J,
      (∀ z ∈ P, s.val (z : OnePoint ℂ) = u z) ∧
      s.area form = (∫ z in P, boundaryAreaDensity form u univ z) ∧
      (∃ x y, s.val x ≠ s.val y) ∧
      Tendsto u (𝓝[≠] (0 : ℂ)) (𝓝 (s.val (0 : ℂ))) ∧
      Tendsto u (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧ ∀ x, s.val x ∈ K := by
  have hP : IsOpen P := isClosed_singleton.isOpen_compl
  let S := ball (0 : ℂ) 1 \ ({0} : Set ℂ)
  have hSP : S ⊆ P := sdiff_subset_compl _ _
  obtain ⟨q,hqK,hq,hqS,hqCR⟩ := CrossBlock.Confined.exists_contMDiffOn_update_of_finite_area_confined
    he heS hK hω hJ one_pos ((hu.of_le (by simp)).mono hSP)
    (fun z hz ↦ hCR z (hSP hz)) (hInt.mono_set hSP) (huK.mono_left hSP)
  let v := Function.update u 0 q
  have hNear (z : ℂ) (hz : z ∈ P) : v =ᶠ[𝓝 z] u :=
    eventually_of_mem (hP.mem_nhds hz) (fun w hw ↦ Function.update_of_ne hw _ _)
  have hv : ContMDiff IC I ∞ v := by
    intro z
    by_cases hz : z = 0
    · subst z
      exact hqS.contMDiffAt (ball_mem_nhds 0 one_pos)
    · exact (hu.contMDiffAt (hP.mem_nhds hz)).congr_of_eventuallyEq (hNear z hz)
  have hvCR (z : ℂ) : mfderiv IC I v z Complex.I = J (v z) (mfderiv IC I v z (1 : ℂ)) := by
    by_cases hz : z = 0
    · subst z
      exact hqCR 0 (mem_ball_self one_pos)
    · rw [(hNear z hz).eq_of_nhds,(hNear z hz).mfderiv_eq]
      exact hCR z hz
  have hvK (z : ℂ) : v z ∈ K := by
    by_cases hz : z = 0
    · simp [v,hz,hqK]
    · rw [(hNear z hz).eq_of_nhds]
      exact huK hz
  have hAe : (Set.indicator P (boundaryAreaDensity form u univ)) =ᵐ[volume]
      boundaryAreaDensity form v univ := by
    filter_upwards [show ∀ᵐ z : ℂ ∂volume, z ≠ 0 by simp [ae_iff]] with z hz
    rw [indicator_of_mem (show z ∈ P from hz),boundaryAreaDensity,boundaryAreaDensity,
      mfderivWithin_univ,mfderivWithin_univ]
    let df (k : ℂ → M) : ℂ →L[ℝ] E := mfderiv IC I k z
    have hD : df v = df u := (hNear z hz).mfderiv_eq (I := IC) (I' := I)
    have hPair : (v z,df v) = (u z,df u) := Prod.ext (hNear z hz).eq_of_nhds hD
    exact (congrArg (fun p : M × (ℂ →L[ℝ] E) ↦ form.eval₂ p.1 (p.2 1) (p.2 Complex.I))
      hPair).symm
  have hvInt : Integrable (boundaryAreaDensity form v univ) :=
    ((integrable_indicator_iff hP.measurableSet).2 hInt).congr hAe
  obtain ⟨s,hs,hArea,hInfty,hsK⟩ := CrossBlock.Confined.exists_holomorphicSphere_of_finite_area_plane_confined
    he heS hK hω hJ (hv.of_le (by simp)) hvCR hvInt hvK
  have hA : s.area form = ∫ z in P, boundaryAreaDensity form u univ z :=
    hArea.trans ((integral_congr_ae hAe.symm).trans (integral_indicator hP.measurableSet))
  have hnC : ∃ x y, s.val x ≠ s.val y := by
    by_contra! h
    have hConst : v = fun _ ↦ v 0 := funext fun x ↦ (hs x).symm.trans ((h (x : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)).trans (hs 0))
    have hZ : (∫ z, boundaryAreaDensity form v univ z) = 0 := by
      rw [hConst]
      simp [boundaryAreaDensity,mfderivWithin_univ,mfderiv_const]
    linarith [hArea,hA]
  have hInner : Tendsto u (𝓝[≠] (0:ℂ)) (𝓝 (s.val (0 : ℂ))) := by
    rw [hs 0]
    simpa [v] using hq
  have hOuter : Tendsto u (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) := by
    apply hInfty.congr'
    filter_upwards [(isCompact_singleton (x := (0:ℂ))).compl_mem_cocompact] with z hz
    exact Function.update_of_ne (show z ≠ 0 from hz) _ _
  exact ⟨s,fun z hz ↦ (hs z).trans (hNear z hz).eq_of_nhds,hA,hnC,hInner,hOuter,hsK⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_comparable_sphere_of_punctured_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_comparable_sphere_of_punctured_limit

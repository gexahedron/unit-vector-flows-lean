module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableSphere
public import JainFirst.Unconditional.ContinuationRemovable.FinitePunctureAssembly

/-! A comparable interior neck may contain finitely many old intrusive
charts. Finite-area removal fills exactly those punctures and infinity,
without changing the preexisting native limit away from the old charts. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000

local notation "IC" => 𝓘(ℝ,ℂ)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M}

/-- Smooth filling of every genuine finite marked coordinate of a
confined interior neck. The filled map equals the original whole germ
off the finite set, so native density agrees there and total area is
unchanged. Infinity is handled afterwards by the standard confined
sphere compactification. -/
theorem exists_interior_comparable_fill_finite
    (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) (F : Finset ℂ)
    {u : ℂ → M} (hu : ContMDiffOn IC I ∞ u (F : Set ℂ)ᶜ)
    (huK : MapsTo u (F : Set ℂ)ᶜ K)
    (hCR : ∀ z ∈ (F : Set ℂ)ᶜ,
      mfderiv IC I u z Complex.I = J (u z) (mfderiv IC I u z (1 : ℂ)))
    (hInt : IntegrableOn (boundaryAreaDensity form u univ) (F : Set ℂ)ᶜ) :
    ∃ v : ℂ → M, ContMDiff IC I ∞ v ∧ MapsTo v univ K ∧
      (∀ z, mfderiv IC I v z Complex.I = J (v z) (mfderiv IC I v z (1 : ℂ))) ∧
      (∀ z ∈ (F : Set ℂ)ᶜ, v =ᶠ[𝓝 z] u) ∧
      EqOn (boundaryAreaDensity form v univ) (boundaryAreaDensity form u univ) (F : Set ℂ)ᶜ ∧
      Integrable (boundaryAreaDensity form v univ) ∧
      (∫ z, boundaryAreaDensity form v univ z) = ∫ z in (F : Set ℂ)ᶜ, boundaryAreaDensity form u univ z := by
  classical
  let P := (F : Set ℂ)ᶜ
  have hP : IsOpen P := F.finite_toSet.isClosed.isOpen_compl
  let Q (q : ℂ) (w : ℂ → M) :=
    w q ∈ K ∧ mfderiv IC I w q Complex.I = J (w q) (mfderiv IC I w q (1 : ℂ))
  have hGerm (q : (F : Set ℂ)) : ∃ (V : Set ℂ) (w : ℂ → M),
      IsOpen V ∧ q.1 ∈ V ∧ ContMDiffOn IC I ∞ w ((univ : Set ℂ) ∩ V) ∧
      EqOn w u (((univ : Set ℂ) ∩ V) \ {q.1}) ∧ Q q.1 w := by
    let X := (F : Set ℂ) \ {q.1}
    have hX : IsClosed X := (F.finite_toSet.subset sdiff_subset).isClosed
    have hq : q.1 ∈ Xᶜ := fun h ↦ h.2 (mem_singleton _)
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.1 (hX.isOpen_compl.mem_nhds hq)
    have hSub : ball q.1 r \ {q.1} ⊆ P := fun _ hz hzF ↦ hBall hz.1 ⟨hzF,hz.2⟩
    obtain ⟨m,hmK,_,hm,hmCR⟩ := CrossBlock.Confined.exists_contMDiffOn_update_of_finite_area_confined
      he heS hK hω hJ hr ((hu.of_le (by simp)).mono hSub)
      (fun z hz ↦ hCR z (hSub hz)) (hInt.mono_set hSub) (huK.mono_left hSub)
    refine ⟨ball q.1 r,Function.update u q.1 m,isOpen_ball,mem_ball_self hr,
      hm.mono inter_subset_right,fun z hz ↦ Function.update_of_ne ?_ _ _,?_⟩
    · exact fun h ↦ hz.2 (mem_singleton_iff.2 h)
    · exact ⟨by simpa only [Function.update_self] using hmK,hmCR q.1 (mem_ball_self hr)⟩
  obtain ⟨v,fill,hEq,hv,hLocal⟩ := exists_fill_finite_punctures
    (S := (univ : Set ℂ)) F.finite_toSet
    (by simpa only [compl_eq_univ_sdiff] using hu) Q hGerm
  rw [← compl_eq_univ_sdiff] at hEq
  have hNear (z : ℂ) (hz : z ∈ P) : v =ᶠ[𝓝 z] u :=
    eventually_of_mem (hP.mem_nhds hz) hEq
  have hvK : MapsTo v univ K := by
    intro z _
    by_cases hz : z ∈ (F : Set ℂ)
    · obtain ⟨_,_,_,_,_,hq,hqEq⟩ := hLocal ⟨z,hz⟩
      rw [nhdsWithin_univ] at hqEq
      rw [hqEq.eq_of_nhds]
      exact hq.1
    · exact (hEq (show z ∈ P from hz)).symm ▸ huK hz
  have hvCR (z : ℂ) : mfderiv IC I v z Complex.I = J (v z) (mfderiv IC I v z (1 : ℂ)) := by
    by_cases hz : z ∈ (F : Set ℂ)
    · obtain ⟨_,_,_,_,_,hq,hqEq⟩ := hLocal ⟨z,hz⟩
      rw [nhdsWithin_univ] at hqEq
      rw [hqEq.eq_of_nhds,hqEq.mfderiv_eq]
      exact hq.2
    · have e0 := hNear z (show z ∈ P from hz)
      rw [e0.eq_of_nhds,e0.mfderiv_eq]
      exact hCR z hz
  have hdensity : EqOn (boundaryAreaDensity form v univ) (boundaryAreaDensity form u univ) P := by
    intro z hz
    have he' := hNear z hz
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_univ]
    let df (k : ℂ → M) : ℂ →L[ℝ] E := mfderiv IC I k z
    have hD : df v = df u := he'.mfderiv_eq (I := IC) (I' := I)
    have hPair : (v z,df v) = (u z,df u) := Prod.ext he'.eq_of_nhds hD
    exact congrArg (fun p : M × (ℂ →L[ℝ] E) ↦ form.eval₂ p.1 (p.2 1) (p.2 Complex.I)) hPair
  have hAe : Set.indicator P (boundaryAreaDensity form u univ) =ᵐ[volume]
      boundaryAreaDensity form v univ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (F.finite_toSet.measure_zero volume)] with z hz
    rw [indicator_of_mem (show z ∈ P from hz)]
    exact (hdensity hz).symm
  exact ⟨v,contMDiffOn_univ.1 hv,hvK,hvCR,hNear,hdensity,
    ((integrable_indicator_iff hP.measurableSet).2 hInt).congr hAe,
    (integral_congr_ae hAe.symm).trans (integral_indicator hP.measurableSet)⟩

/-- Extend the actual limit across finite previously represented holes
and infinity. Positive original mass off the holes yields a truly
nonconstant sphere, not a separate unrelated curve. -/
theorem exists_interior_comparable_sphere_of_finite_punctured_limit
    (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) (F : Finset ℂ)
    {u : ℂ → M} (hu : ContMDiffOn IC I ∞ u (F : Set ℂ)ᶜ)
    (huK : MapsTo u (F : Set ℂ)ᶜ K)
    (hCR : ∀ z ∈ (F : Set ℂ)ᶜ,
      mfderiv IC I u z Complex.I = J (u z) (mfderiv IC I u z (1 : ℂ)))
    (hInt : IntegrableOn (boundaryAreaDensity form u univ) (F : Set ℂ)ᶜ)
    (hPos : 0 < ∫ z in (F : Set ℂ)ᶜ, boundaryAreaDensity form u univ z) :
    ∃ s : HolomorphicSphere J,
      (∀ z ∉ F, s.val (z : OnePoint ℂ) = u z) ∧
      EqOn (boundaryAreaDensity form (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) univ)
        (boundaryAreaDensity form u univ) (F : Set ℂ)ᶜ ∧
      Integrable (boundaryAreaDensity form (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) univ) ∧
      s.area form = (∫ z in (F : Set ℂ)ᶜ, boundaryAreaDensity form u univ z) ∧
      (∃ z y, s.val z ≠ s.val y) ∧
      Tendsto u (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧ ∀ x, s.val x ∈ K := by
  obtain ⟨v,hv,hvK,hvCR,hNear,hDen,hvInt,hvA⟩ :=
    exists_interior_comparable_fill_finite hω hJ he heS hK F hu huK hCR hInt
  obtain ⟨s,hs,hsA,hsInf,hsK⟩ := CrossBlock.Confined.exists_holomorphicSphere_of_finite_area_plane_confined
    he heS hK hω hJ (hv.of_le (by simp)) hvCR hvInt (fun z ↦ hvK (mem_univ z))
  have hS : (fun z : ℂ ↦ s.val (z : OnePoint ℂ)) = v := funext hs
  have hN : ∃ z y, s.val z ≠ s.val y := by
    by_contra! h
    have hConst : v = fun _ ↦ v 0 := funext fun x ↦ (hs x).symm.trans ((h (x : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ)).trans (hs 0))
    have h0 : (∫ z, boundaryAreaDensity form v univ z) = 0 := by
      rw [hConst]
      simp [boundaryAreaDensity,mfderivWithin_univ,mfderiv_const]
    linarith [hPos,hvA]
  refine ⟨s,fun z hz ↦ (hs z).trans (hNear z hz).eq_of_nhds,
    hS ▸ hDen,hS ▸ hvInt,hsA.trans hvA,hN,?_,hsK⟩
  apply hsInf.congr'
  filter_upwards [F.finite_toSet.isCompact.compl_mem_cocompact] with z hz
  exact (hNear z hz).eq_of_nhds

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_comparable_fill_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_comparable_fill_finite

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_comparable_sphere_of_finite_punctured_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_comparable_sphere_of_finite_punctured_limit

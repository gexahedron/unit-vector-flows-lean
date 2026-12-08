module

public import JainFirst.Unconditional.ContinuationRemovable.FinitePunctureAssembly
public import JainFirst.Unconditional.CrossBlock.Compactness.BoundaryRemoval
public import JainFirst.Unconditional.CrossBlock.Compactness.PunctureLimit

/-! Remove only the finite already collapsed points of the comparable
half-plane. Interior points and real points use their respective true
finite-area removability results. The global filling preserves every
unpunctured value and the original area almost everywhere. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem boundary_eq_deriv_of_germ {u v : ℂ → M} {z : ℂ}
    (hG : u =ᶠ[𝓝[HP] z] v) (hz : z ∈ HP) :
    (mfderivWithin IC I u HP z : ℂ →L[ℝ] E) = mfderivWithin IC I v HP z := by
  have h := hG.mfderivWithin_eq_of_mem (I := IC) (I' := I) hz
  exact h

theorem exists_fill_finite_comparable_halfPlane
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    {e : M → W} (he : IsSmoothEmbedding I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    {Z : Set ℂ} (hZ : Z.Finite) (hZP : Z ⊆ HP) {v : ℂ → M}
    (hv : ContMDiffOn IC I ∞ v (HP \ Z)) (hvK : MapsTo v (HP \ Z) K)
    (hvL : ∀ z ∉ Z, z.im = 0 → v z ∈ range j)
    (hCR : ∀ z ∈ HP \ Z, mfderivWithin IC I v HP z Complex.I =
      J (v z) (mfderivWithin IC I v HP z (1 : ℂ)))
    (hInt : IntegrableOn (boundaryAreaDensity form v HP) HP) :
    ∃ w : ℂ → M, EqOn w v (HP \ Z) ∧ ContMDiffOn IC I ∞ w HP ∧ MapsTo w HP K ∧
      (∀ z, z.im = 0 → w z ∈ range j) ∧
      (∀ z ∈ HP, mfderivWithin IC I w HP z Complex.I = J (w z) (mfderivWithin IC I w HP z (1 : ℂ))) ∧
      IntegrableOn (boundaryAreaDensity form w HP) HP ∧
      boundaryAreaDensity form w HP =ᵐ[volume.restrict HP] boundaryAreaDensity form v HP := by
  let Q (z : ℂ) (w : ℂ → M) := w z ∈ K ∧ (z.im = 0 → w z ∈ range j) ∧
    mfderivWithin IC I w HP z Complex.I = J (w z) (mfderivWithin IC I w HP z (1 : ℂ))
  have hGerm (z : Z) : ∃ (U : Set ℂ) (w : ℂ → M),
      IsOpen U ∧ z.1 ∈ U ∧ ContMDiffOn IC I ∞ w (HP ∩ U) ∧
      EqOn w v ((HP ∩ U) \ {z.1}) ∧ Q z.1 w := by
    let O := (Z \ {(z : ℂ)})ᶜ
    have hO : IsOpen O := ((hZ.subset sdiff_subset).isClosed).isOpen_compl
    have hzO : (z : ℂ) ∈ O := fun h ↦ h.2 (mem_singleton _)
    have hZPoint (q : ℂ) (hq : q ∈ O) (hNe : q ∉ ({(z : ℂ)} : Set ℂ)) : q ∉ Z :=
      fun h ↦ hq ⟨h,hNe⟩
    have hzHP : (z : ℂ) ∈ HP := hZP z.2
    by_cases hz₀ : (z : ℂ).im = 0
    · obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hzO)
      have hMap : HP ∩ (ball (z : ℂ) r \ {(z : ℂ)}) ⊆ HP \ Z :=
        fun q hq ↦ ⟨hq.1,hZPoint q (hR hq.2.1) hq.2.2⟩
      obtain ⟨q,hqL,_hLim,_hCont,⟨r',hr',hSm,hEq⟩,hqK⟩ :=
        CrossBlock.Confined.exists_smooth_lagrangian_boundary_filling_of_isClosed_confined
          he hK hClosed hω.isNondegenerate hω.isClosed hJ hL hz₀ hr
          ((hv.mono hMap).of_le (by simp)) (fun q hq ↦ hCR q (hMap hq))
          (fun q hq hi ↦ hvL q (hMap ⟨hi.ge,hq⟩).2 hi)
          (hInt.mono_set inter_subset_left) (hvK.mono_left hMap)
      refine ⟨ball (z : ℂ) r',Function.update v z q,isOpen_ball,mem_ball_self hr'.1,
        hSm,fun w hw ↦ Function.update_of_ne (mem_singleton_iff.not.1 hw.2) _ _,?_⟩
      change Function.update v z q z ∈ K ∧ _ ∧ _
      simp only [Function.update_self]
      exact ⟨hqK,fun _ ↦ hqL,hEq _ ⟨hzHP,mem_ball_self hr'.1⟩⟩
    · have hzI : 0 < (z : ℂ).im := lt_of_le_of_ne hzHP (Ne.symm hz₀)
      let P := {q : ℂ | 0 < q.im}
      have hP : IsOpen P := isOpen_lt continuous_const Complex.continuous_im
      obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 ((hO.inter hP).mem_nhds ⟨hzO,hzI⟩)
      have hNH (q : ℂ) (hq : q ∈ ball (z : ℂ) r) : HP ∈ 𝓝 q :=
        mem_of_superset (hP.mem_nhds (hR hq).2) (fun q hp ↦ (show 0 < q.im from hp).le)
      have hMap : ball (z : ℂ) r \ {(z : ℂ)} ⊆ HP \ Z :=
        fun q hq ↦ ⟨(show 0 < q.im from (hR hq.1).2).le,hZPoint q (hR hq.1).1 hq.2⟩
      have hEnergy : IntegrableOn (boundaryAreaDensity form v univ) (ball (z : ℂ) r \ {(z : ℂ)}) := by
        have hb := hInt.mono_set (hMap.trans sdiff_subset)
        refine hb.congr_fun (fun q hq ↦ ?_) (measurableSet_ball.diff (measurableSet_singleton _))
        simp only [boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_of_mem_nhds (hNH q hq.1)]
      obtain ⟨q,hqK,_hlim,hSm,hEq⟩ :=
        CrossBlock.Confined.exists_contMDiffOn_update_of_finite_area_confined he.isEmbedding he.contMDiff hK
          hω hJ hr ((hv.mono hMap).of_le (by simp))
          (fun q hq ↦ by simpa only [mfderivWithin_of_mem_nhds (hNH q hq.1)] using hCR q (hMap hq))
          hEnergy (hvK.mono_left hMap)
      refine ⟨ball (z : ℂ) r,Function.update v z q,isOpen_ball,mem_ball_self hr,hSm.mono inter_subset_right,
        fun w hw ↦ Function.update_of_ne (mem_singleton_iff.not.1 hw.2) _ _,?_⟩
      change Function.update v z q z ∈ K ∧ _ ∧ _
      simp only [Function.update_self]
      exact ⟨hqK,fun him ↦ False.elim (hz₀ him),by
        simpa only [mfderivWithin_of_mem_nhds (hNH z (mem_ball_self hr))] using hEq z (mem_ball_self hr)⟩
  obtain ⟨w,φ,hEq,hSm,hPhi⟩ := ContinuationRemovable.exists_fill_finite_punctures
    hZ hv Q hGerm
  have hOff (z : ℂ) (hz : z ∉ Z) : w =ᶠ[𝓝[HP] z] v :=
    eventuallyEq_of_mem (inter_mem_nhdsWithin HP (hZ.isClosed.isOpen_compl.mem_nhds hz)) hEq
  have hPoint (z : ℂ) (hz : z ∈ HP) : Q z w := by
    by_cases h : z ∈ Z
    · obtain ⟨V,hV,hzV,hSm',hEq',hQ',hEv⟩ := hPhi ⟨z,h⟩
      have hVal := hEv.eq_of_nhdsWithin hz
      have hDer := boundary_eq_deriv_of_germ (I := I) hEv hz
      change w z ∈ K ∧ (z.im = 0 → w z ∈ range j) ∧
        (mfderivWithin IC I w HP z : ℂ →L[ℝ] E) Complex.I =
          J (w z) ((mfderivWithin IC I w HP z : ℂ →L[ℝ] E) (1 : ℂ))
      rw [hVal,hDer]
      exact hQ'
    · have hVal := hEq ⟨hz,h⟩
      have hDer := boundary_eq_deriv_of_germ (I := I) (hOff z h) hz
      change w z ∈ K ∧ (z.im = 0 → w z ∈ range j) ∧
        (mfderivWithin IC I w HP z : ℂ →L[ℝ] E) Complex.I =
          J (w z) ((mfderivWithin IC I w HP z : ℂ →L[ℝ] E) (1 : ℂ))
      rw [hVal,hDer]
      exact ⟨hvK ⟨hz,h⟩,hvL z h,hCR z ⟨hz,h⟩⟩
  have hAE : boundaryAreaDensity form w HP =ᵐ[volume.restrict HP] boundaryAreaDensity form v HP := by
    have hAvoid : ∀ᵐ z : ℂ ∂volume, z ∉ Z := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hZ.measure_zero (volume : Measure ℂ)
    filter_upwards [ae_restrict_mem (isClosed_le continuous_const Complex.continuous_im).measurableSet,
      ae_restrict_of_ae hAvoid] with z hz hz'
    have hVal := hEq ⟨hz,hz'⟩
    have hDer := boundary_eq_deriv_of_germ (I := I) (hOff z hz') hz
    simp only [boundaryAreaDensity]
    change form.eval₂ (w z) ((mfderivWithin IC I w HP z : ℂ →L[ℝ] E) (1 : ℂ))
      ((mfderivWithin IC I w HP z : ℂ →L[ℝ] E) Complex.I) = _
    rw [hVal,hDer]
  exact ⟨w,hEq,hSm,(fun z hz ↦ (hPoint z hz).1),(fun z hz ↦ (hPoint z hz.ge).2.1 hz),
    (fun z hz ↦ (hPoint z hz).2.2),hInt.congr hAE.symm,hAE⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_fill_finite_comparable_halfPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_fill_finite_comparable_halfPlane

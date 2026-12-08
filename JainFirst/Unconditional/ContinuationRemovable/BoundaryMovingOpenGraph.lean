module

public import JainFirst.Unconditional.CrossBlock.Compactness.BoundaryRemoval
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLift
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLabels
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphClosedEquation
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryEnergy
import all JainFirst.StripCompactnessRescaling

/-! Removable singularity of the locally tame continuation graph. An open
taming neighborhood of the compact graph image suffices. No continuous
limit at the puncture is an input. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open ContinuationCentralSmallEnergy ContinuationCentralEquationPassage StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M V F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

local notation "Ic" => 𝓘(ℝ, ℂ)

theorem halfDisc_punctured_positive_ae (r : ℝ) :
    ∀ᵐ z ∂volume.restrict (boundaryHalfPlane ∩ ball 0 r), z ∈ ball 0 r ∧ 0 < z.im := by
  have hM : MeasurableSet (boundaryHalfPlane ∩ ball 0 r) :=
    (isClosed_le continuous_const continuous_im).measurableSet.inter measurableSet_ball
  have h0 : ∀ᵐ z : ℂ, z.im ≠ 0 := by
    rw [ae_iff]
    simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
  filter_upwards [ae_restrict_mem hM, ae_restrict_of_ae h0] with z hz hz0
  exact ⟨hz.2, lt_of_le_of_ne hz.1 (Ne.symm hz0)⟩

/-- On a closed half-disc of radius less than one, the upper strip edge does
not enter the local coordinates. -/
theorem puncturedHalfDisc_eq_complexStrip (r : ℝ) (hr : r ≤ 1) :
    boundaryHalfPlane ∩ (ball 0 r \ {(0 : ℂ)}) =
      complexStrip ∩ (ball 0 r \ {(0 : ℂ)}) := by
  ext z
  constructor
  · intro hz
    have him : z.im < r := by
      exact (le_abs_self z.im).trans_lt ((Complex.abs_im_le_norm z).trans_lt
        (by simpa [mem_ball,dist_eq_norm] using hz.2.1))
    exact ⟨⟨hz.1,him.le.trans hr⟩,hz.2⟩
  · exact fun hz ↦ ⟨hz.1.1,hz.2⟩

/-- Removability for a true homogeneous graph on a confined half-disc, using
the actual graph Lagrangian and the scaled closed form on a tame open
neighborhood of the confined image. -/
theorem open_graph_halfDisc_removal
    {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate) (hClosed : Ω.IsClosed)
    (J : SmoothAlmostComplexStructure I M) (U : Opens M) (base : U)
    (hTame : SmoothTwoForm.Tames
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω : SmoothTwoForm I U)
      (restrictGraphStructure J U))
    {j : N → M} (hj : hΩ.IsLagrangianEmbedding I' j) (hCJ : IsClosed (range j))
    {e : M → V} (he : IsSmoothEmbedding I 𝓘(ℝ,V) ∞ e)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    {u : ℂ → M} {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hu : ContMDiffOn Ic I ∞ u (boundaryHalfPlane ∩ (ball 0 R \ {0})))
    (hwK : MapsTo u (boundaryHalfPlane ∩ (ball 0 R \ {0})) K)
    (hCR : ∀ z ∈ ball 0 R, 0 < z.im →
      mfderiv Ic I u z Complex.I = J (u z) (mfderiv Ic I u z (1 : ℂ)))
    (hTrace : ∀ z ∈ ball 0 R \ {0}, z.im = 0 → u z ∈ range j)
    (hEnergy : IntegrableOn (boundaryAreaDensity Ω u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball 0 R)) :
    ∃ q ∈ range j, q ∈ K ∧ Tendsto u (𝓝[boundaryHalfPlane \ {0}] 0) (𝓝 q) ∧ ∃ r ∈ Ioo 0 R,
      ContMDiffOn Ic I ∞ (Function.update u 0 q) (boundaryHalfPlane ∩ ball 0 r) := by
  classical
  let S := boundaryHalfPlane ∩ (ball 0 R \ {0})
  let SU := ball (0 : ℂ) R \ {0}
  have hSU : IsOpen SU := isOpen_ball.sdiff isClosed_singleton
  let w (z : ℂ) : U := if h : u z ∈ U then ⟨u z,h⟩ else base
  have hwu (z : ℂ) (hz : z ∈ S) : (w z : M) = u z := by
    have hh : u z ∈ U := hKU (hwK hz)
    change ↑(if h : u z ∈ U then (⟨u z,h⟩ : U) else base) = u z
    rw [dite_eq_left hh]
  have hw : ContMDiffOn Ic I ∞ w S := by
    apply (ContMDiffOn.subtypeVal_comp_iff U _ S).mp
    exact hu.congr hwu
  let JU := restrictGraphStructure J U
  let ΩU : SmoothTwoForm I U := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω
  have heq {z : ℂ} (hz : z ∈ ball 0 R) (hi : 0 < z.im) :
      (Subtype.val : U → M) ∘ w =ᶠ[𝓝 z] u := by
    have ho : IsOpen (ball (0 : ℂ) R ∩ {y : ℂ | 0 < y.im}) :=
      isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
    filter_upwards [ho.mem_nhds ⟨hz,hi⟩] with q hq
    have hiq : 0 < q.im := hq.2
    exact hwu q ⟨hiq.le, hq.1,fun h0 ↦ by
      have hh : q = 0 := h0
      simp [hh] at hiq⟩
  have hDer {z : ℂ} (hz : z ∈ ball 0 R) (hi : 0 < z.im) (a : ℂ) :
      (Manifold.tangentSpaceOpenEquiv (I := I) (w z)) (mfderiv Ic I w z a) =
        mfderiv Ic I u z a := by
    have h := DFunLike.congr_fun ((heq hz hi).mfderiv_eq (I := Ic) (I' := I)) a
    erw [Manifold.mfderiv_subtype_val_comp_apply] at h
    change mfderiv Ic I w z a = mfderiv Ic I u z a at h
    erw [Manifold.tangentSpaceOpenEquiv_apply]
    exact h
  have hInt : ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ SU,
      mfderiv Ic I w z Complex.I = JU (w z) (mfderiv Ic I w z (1 : ℂ)) := by
    intro z hz
    let L := Manifold.tangentSpaceOpenEquiv (I := I) (w z)
    apply L.injective
    have hbase := (heq hz.2.1 hz.1.1).eq_of_nhds
    have heprec :
        JU (w z) (mfderiv Ic I w z (1 : ℂ)) =
          L.symm (J (w z : M) (L (mfderiv Ic I w z (1 : ℂ)))) := by
      rw [show JU = restrictGraphStructure J U from rfl,restrictGraphStructure,
        ContMDiffAlmostComplexStructure.toSmooth_apply,ContMDiffAlmostComplexStructure.restrictOpen_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply]
    erw [heprec,ContinuousLinearEquiv.apply_symm_apply,hDer hz.2.1 hz.1.1,hDer hz.2.1 hz.1.1]
    change (w z : M) = u z at hbase
    rw [hbase]
    exact hCR z hz.2.1 hz.1.1
  have hCRU : ∀ z ∈ S,
      mfderivWithin Ic I w boundaryHalfPlane z Complex.I =
        JU (w z) (mfderivWithin Ic I w boundaryHalfPlane z (1 : ℂ)) := by
    intro z hz
    have hS : S = complexStrip ∩ SU := puncturedHalfDisc_eq_complexStrip R hR1
    have hw' : ContMDiffOn Ic I ∞ w (complexStrip ∩ SU) := hS ▸ hw
    have hz' : z ∈ complexStrip ∩ SU := hS ▸ hz
    have h := closed_graph_equation_of_interior hSU hw' hInt z hz'
    rw [← hS, mfderivWithin_inter (hSU.mem_nhds hz.2)] at h
    exact h
  let jU := openGraphLabel U hj.isImmersion.contMDiff.continuous
  have hjU := openGraphLabel_isLagrangian U hΩ hj
  have hcU := openGraphLabel_closed U hj.isImmersion.contMDiff.continuous hCJ
  have hTr : ∀ z ∈ ball 0 R \ {0}, z.im = 0 → w z ∈ range jU := by
    intro z hz hi
    rw [show range jU = Subtype.val ⁻¹' range j from openGraphLabel_range ..]
    change (w z : M) ∈ range j
    rw [hwu z ⟨hi.ge,hz⟩]
    exact hTrace z hz hi
  have hEn : IntegrableOn (boundaryAreaDensity ΩU w boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball 0 R) := by
    apply hEnergy.congr
    filter_upwards [halfDisc_punctured_positive_ae R] with z hz
    have hh := (isOpen_lt continuous_const continuous_im).mem_nhds hz.2
    have hnh : boundaryHalfPlane ∈ 𝓝 z := mem_of_superset hh (fun _ q ↦ q.le)
    have hbase := (heq hz.1 hz.2).eq_of_nhds
    change (w z : M) = u z at hbase
    simp only [boundaryAreaDensity,mfderivWithin_of_mem_nhds hnh]
    change _ = (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω
      : SmoothTwoForm I U).eval₂ _ _ _
    rw [SmoothForm.eval₂_mpullback, Manifold.mfderiv_subtype_val]
    erw [hDer hz.1 hz.2 (1 : ℂ),hDer hz.1 hz.2 Complex.I,hbase]
  let K' : Set U := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := by
    apply U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_iff.2
    have hImage : (Subtype.val : U → M) '' K' = K := by
      ext x
      constructor
      · rintro ⟨q,hq,rfl⟩
        exact hq
      · intro hx
        exact ⟨⟨x,hKU hx⟩,hx,rfl⟩
    exact hImage.symm ▸ hK
  have hwK' : MapsTo w S K' := by
    intro z hz
    change (w z : M) ∈ K
    rw [hwu z hz]
    exact hwK hz
  have heU : IsSmoothEmbedding I 𝓘(ℝ,V) ∞ (e ∘ (Subtype.val : U → M)) := by
    refine ⟨?_,he.isEmbedding.comp IsEmbedding.subtypeVal⟩
    exact isImmersion_comp_subtypeVal_iff.2 (fun p _ ↦ he.isImmersion.isImmersionAt p)
  obtain ⟨q,hq,hlim,hcont,⟨r,hr,hs,_⟩,hqK⟩ :=
    Unconditional.CrossBlock.Confined.exists_smooth_lagrangian_boundary_filling_of_isClosed_confined
      heU hK' hcU (hΩ.mpullback_subtype_val U) (hClosed.mpullback _ _)
      hTame hjU (by simp) hR (hw.of_le (by simp)) hCRU hTr hEn hwK'
  have hqJ := hq
  rw [show range jU = Subtype.val ⁻¹' range j from openGraphLabel_range ..] at hqJ
  have hLim : Tendsto u (𝓝[boundaryHalfPlane \ {0}] 0) (𝓝 (q : M)) := by
    have hevent : ((Subtype.val : U → M) ∘ w) =ᶠ[𝓝[boundaryHalfPlane \ {0}] 0] u := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR)] with z hz hball
      exact hwu z ⟨hz.1,hball,hz.2⟩
    exact ((continuous_subtype_val.tendsto q).comp hlim).congr' hevent
  refine ⟨q,hqJ,hqK,hLim,r,hr,?_⟩
  refine (contMDiff_subtype_val.comp_contMDiffOn hs).congr ?_
  intro z hz
  by_cases h0 : z = 0
  · simp [h0]
  · have hz' : z ∈ S := ⟨hz.1,ball_subset_ball hr.2.le hz.2,h0⟩
    simpa [Function.update_of_ne h0] using (hwu z hz').symm

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.open_graph_halfDisc_removal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.open_graph_halfDisc_removal

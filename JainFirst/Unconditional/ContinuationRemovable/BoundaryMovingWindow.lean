module

public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingOpenGraph
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingRead
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.RestrictGraphTame
public import JainFirst.StableExtraction2Area

/-! Boundary puncture removal for the original continuation equation.
The smooth reading is carried back to the original real strip and original
Hamiltonian target, at the same physical source point. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open ContinuationCentralSmallEnergy Floer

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
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

private theorem halfDisc_punctured_neBot : NeBot (𝓝[boundaryHalfPlane \ {0}] (0 : ℂ)) := by
  let ray (s : ℝ) : ℂ := s
  have hray : Tendsto ray (𝓝[>] 0) (𝓝[boundaryHalfPlane \ {0}] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous ray).tendsto' 0 0 (by simp [ray])), ?_⟩
    exact eventually_mem_nhdsWithin.mono fun s hs ↦
      ⟨by simp [ray,boundaryHalfPlane], by simpa [ray] using (mem_Ioi.1 hs).ne'⟩
  exact hray.neBot

/-- Finite native energy and compact confinement remove a boundary puncture
of the original continuation equation. The only geometry supplied as inputs
is its actual graph straightening, tame neighborhood, and closed boundary
Lagrangian. In particular no extension or limit value is supplied. -/
theorem gauged_continuation_boundary_removable
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M)) (hf : form.IsNondegenerate)
    (D : ContinuationData form) {Ω : SmoothTwoForm Ig (R2 × M)}
    (hΩ : Ω.IsNondegenerate) (hClosed : Ω.IsClosed)
    (U : Opens (R2 × M)) (base : U)
    (hTame : ∀ q ∈ U, ∀ a ≠ 0, 0 < Ω.eval₂ q a
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D) q a))
    {j : N → R2 × M} (hj : hΩ.IsLagrangianEmbedding I' j) (hCJ : IsClosed (range j))
    {e : R2 × M → V} (he : IsSmoothEmbedding Ig 𝓘(ℝ,V) ∞ e)
    {K : Set M} (hK : IsCompact K) {Kg : Set (R2 × M)} (hKg : IsCompact Kg)
    (hKgU : Kg ⊆ U) (upper : Bool) {p : R2} (hp : p.2 = if upper then 1 else 0)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {v : R2 → M}
    (hv : ContMDiffOn Ib I ∞ v ((closedStrip ∩ ball p R) \ {p}))
    (hEq : ∀ z ∈ openStrip ∩ ball p R, LocalContinuationEquation D v z)
    (hEn : IntegrableOn (localContinuationDensity D v) (closedStrip ∩ ball p R))
    (hvK : MapsTo v ((closedStrip ∩ ball p R) \ {p}) K)
    (hgK : MapsTo (fun z ↦ G.symm (z,v z)) ((closedStrip ∩ ball p R) \ {p}) Kg)
    (hTrace : ∀ z ∈ ball p R \ {p}, z.2 = p.2 → G.symm (z,v z) ∈ range j) :
    ∃ q ∈ range j, q ∈ Kg ∧ (G q).1 = p ∧ ∃ r ∈ Ioo 0 R,
      ContMDiffOn Ib I ∞ (Function.update v p (G q).2) (closedStrip ∩ ball p r) := by
  classical
  let A := boundarySourceAffine upper p
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
  let w : R2 → R2 × M := fun z ↦ G.symm (z,v z)
  let u := w ∘ A
  let S := (closedStrip ∩ ball p R) \ {p}
  let T := boundaryHalfPlane ∩ (ball 0 R \ {0})
  let P := boundaryHalfPlane ∩ ball 0 R
  let B : Set ℂ := ball 0 R ∩ {z | 0 < z.im}
  have hB : IsOpen B := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hA : ContMDiff Ic Ib ∞ A := boundarySourceAffine_smooth upper p
  have hAT : MapsTo A T S := boundarySourceAffine_maps_punctured upper hp hR1
  have hw : ContMDiffOn Ib Ig ∞ w S :=
    G.symm.contMDiff.comp_contMDiffOn (contMDiff_id.contMDiffOn.prodMk hv)
  have hu : ContMDiffOn Ic Ig ∞ u T := hw.comp hA.contMDiffOn hAT
  have hIn {z : ℂ} (hz : z ∈ B) :
      A z ∈ openStrip ∩ ball p R ∧ A z ∈ S := by
    have hball := boundarySourceAffine_mem_ball upper p hz.1
    have hst := boundarySourceAffine_mem_openStrip upper hp hR1 hz.1 hz.2
    have hneq : z ≠ 0 := by
      intro heq
      have hh := hz.2
      simp [heq] at hh
    have hi : z ∈ boundaryHalfPlane := (show 0 < z.im from hz.2).le
    exact ⟨⟨hst,hball⟩,hAT ⟨hi,hz.1,hneq⟩⟩
  have hD (z : ℂ) (hz : z ∈ B) : MDifferentiableAt Ib I v (A z) := by
    have hO : IsOpen ((openStrip ∩ ball p R) \ {p}) :=
      ((isOpen_Ioo.preimage continuous_snd).inter isOpen_ball).sdiff isClosed_singleton
    have hm : S ∈ 𝓝 (A z) :=
      mem_of_superset (hO.mem_nhds ⟨(hIn hz).1,(hIn hz).2.2⟩)
        (fun _ hx ↦ ⟨⟨⟨hx.1.1.1.le,hx.1.1.2.le⟩,hx.1.2⟩,hx.2⟩)
    exact ((hv _ (hIn hz).2).contMDiffAt hm).mdifferentiableAt (by simp)
  have hDg (z : ℂ) (hz : z ∈ B) : MDifferentiableAt Ib Ig w (A z) :=
    (G.symm.contMDiff.mdifferentiableAt (by simp)).comp (A z)
      (mdifferentiableAt_id.prodMk (hD z hz))
  have hCR : ∀ z ∈ ball 0 R, 0 < z.im →
      mfderiv Ic Ig u z Complex.I = J (u z) (mfderiv Ic Ig u z (1 : ℂ)) := by
    intro z hz hzi
    have hzb : z ∈ B := ⟨hz,hzi⟩
    exact boundarySourceAffine_graph_equation upper p J (hDg z hzb)
      (local_gauged_graph_equation G hf (hD z hzb) (hEq _ (hIn hzb).1))
  have hTr : ∀ z ∈ ball 0 R \ {0}, z.im = 0 → u z ∈ range j := by
    intro z hz hi
    have hs := hAT (show z ∈ T from ⟨hi.ge,hz⟩)
    exact hTrace _ ⟨hs.1.2,hs.2⟩ (boundarySourceAffine_trace upper p hi)
  obtain ⟨C,hC,hUpper⟩ := exists_local_gauged_graph_area_le G hf D Ω
    (isCompact_closedBall (x := p) (r := R)) hK
  have hAt : ∀ᵐ z ∂volume.restrict P, z ∈ B := halfDisc_punctured_positive_ae R
  have hme : volume.restrict P ≤ volume.restrict B := by
    apply Measure.restrict_mono_ae
    have hP : MeasurableSet P :=
      (isClosed_le continuous_const continuous_im).measurableSet.inter measurableSet_ball
    exact (ae_restrict_iff' hP).1 hAt
  have hEnA : IntegrableOn ((localContinuationDensity D v) ∘ A) P := by
    have hh := ((measurePreserving_boundarySourceAffine upper p).integrableOn_comp_preimage
      (measurableEmbedding_boundarySourceAffine upper p)).2 hEn
    exact hh.mono_set (fun z hz ↦ ⟨boundarySourceAffine_mem_strip upper hp hR1 hz,
      boundarySourceAffine_mem_ball upper p hz.2⟩)
  have hOne : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) P :=
    integrableOn_const (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right))
  have hUB : ContMDiffOn Ic Ig ∞ u B := by
    refine hu.mono fun z hz ↦ ⟨(show 0 < z.im from hz.2).le,hz.1,?_⟩
    intro h0
    have hi := hz.2
    change z = 0 at h0
    simp [h0] at hi
  have hMeas : AEStronglyMeasurable (boundaryAreaDensity Ω u boundaryHalfPlane) (volume.restrict P) := by
    have hcont := StableExtraction.continuousOn_boundaryAreaDensity Ω hB.uniqueDiffOn
      (hUB.of_le (by simp))
    exact ((hcont.aestronglyMeasurable hB.measurableSet).mono_measure hme).congr
      (hAt.mono fun z hz ↦ by
        have hnh : boundaryHalfPlane ∈ 𝓝 z :=
          mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hz.2) (fun _ h ↦ h.le)
        simp only [boundaryAreaDensity, mfderivWithin_of_mem_nhds (hB.mem_nhds hz),
          mfderivWithin_of_mem_nhds hnh])
  have hEnU : IntegrableOn (boundaryAreaDensity Ω u boundaryHalfPlane) P := by
    apply ((hOne.add hEnA).const_mul C).mono' hMeas
    filter_upwards [hAt] with z hz
    have hnh : boundaryHalfPlane ∈ 𝓝 z :=
      mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hz.2) (fun _ h ↦ h.le)
    have hnonneg : 0 ≤ boundaryAreaDensity Ω u boundaryHalfPlane z := by
      simp only [boundaryAreaDensity,mfderivWithin_of_mem_nhds hnh,hCR z hz.1 hz.2]
      by_cases h0 : mfderiv Ic Ig u z (1 : ℂ) = 0
      · simp [h0]
      · have hk : u z ∈ Kg := hgK (hIn hz).2
        exact (hTame _ (hKgU hk) _ h0).le
    rw [Real.norm_eq_abs,abs_of_nonneg hnonneg,boundarySourceAffine_area_eq upper p Ω (hDg z hz) hz.2]
    exact hUpper (hD z hz) (hEq _ (hIn hz).1) (ball_subset_closedBall (hIn hz).1.2)
      (hvK (hIn hz).2)
  have hTU := restrictGraphStructure_tame U (fun q hq a ha ↦ hTame q hq a ha)
  obtain ⟨q,hqj,hqK,hlim,r,hr,huFill⟩ :=
    open_graph_halfDisc_removal hΩ hClosed J U base hTU hj hCJ he hKg hKgU hR hR1
      hu (hgK.comp hAT) hCR hTr hEnU
  have hProj : (G q).1 = p := by
    let _ := halfDisc_punctured_neBot
    have hL : Tendsto (fun z ↦ (G (u z)).1) (𝓝[boundaryHalfPlane \ {0}] 0) (𝓝 (G q).1) :=
      (continuous_fst.comp G.contMDiff.continuous).continuousAt.tendsto.comp hlim
    have heq : (fun z ↦ (G (u z)).1) = A := funext fun _ ↦ by simp [u,w]
    rw [heq] at hL
    have hAp : Tendsto A (𝓝[boundaryHalfPlane \ {0}] 0) (𝓝 p) :=
      (hA.continuous.tendsto' 0 p (boundarySourceAffine_zero upper p)).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hL hAp
  let Ainv := boundarySourceAffineInv upper p
  have hAinv : ContMDiff Ib Ic ∞ Ainv := boundarySourceAffineInv_smooth upper p
  let read : R2 × M → M := fun z ↦ (G z).2
  have hread : ContMDiff Ig I ∞ read := contMDiff_snd.comp G.contMDiff
  refine ⟨q,hqj,hqK,hProj,r/2,⟨by linarith [hr.1],by linarith [hr.1,hr.2]⟩,?_⟩
  refine ((hread.comp_contMDiffOn huFill).comp hAinv.contMDiffOn
    (fun z hz ↦ boundarySourceAffineInv_mem_halfDisc upper hp hz)).congr ?_
  intro z _
  have hId : A (Ainv z) = z := boundarySourceAffine_rightInverse upper p z
  have hAz : A 0 = p := boundarySourceAffine_zero upper p
  by_cases hz : z = p
  · have hi : Ainv z = 0 := boundarySourceAffine_injective upper p (hId.trans (hz.trans hAz.symm))
    have hip : Ainv p = 0 := hz ▸ hi
    simp [hz,hip,read]
  · have hi : Ainv z ≠ 0 := fun h ↦ hz (hId.symm.trans ((congrArg A h).trans hAz))
    simp [Function.update_of_ne hz,Function.update_of_ne hi,read,u,w,hId]

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.gauged_continuation_boundary_removable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.gauged_continuation_boundary_removable

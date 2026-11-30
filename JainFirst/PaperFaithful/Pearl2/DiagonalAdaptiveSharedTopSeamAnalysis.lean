module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamDisc
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopGhostAnalysis
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionAnalysis
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionGauge
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.TopUnaryFrames

/-! The actual Gromov root maps and chart derivatives at any fixed attaching point. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

abbrev seamBasedMap (q : TrineLevel) (i : Fin 3) : ℂ → TrineProduct :=
  (triangleRotatedReference i (basedRotation i q)).map.val

private theorem seamBasedMap_smooth (q : TrineLevel) (i : Fin 3) :
    ContMDiff 𝓘(ℝ, ℂ) triangleModel ∞ (seamBasedMap q i) := by
  let g := triangleProjectiveRotation (basedRotation i q)
  let f := triangleProjectiveRotation (Incidence.normalizeRotation i)
  apply (g.contMDiff.comp (f.symm.contMDiff.comp (axialMap_smooth i))).congr
  intro z
  change (triangleRotatedReference i (basedRotation i q)).map.val z =
    g (f.symm ((triangleRotatedReference i (Incidence.normalizeRotation i)).map.val z))
  rw [triangleRotatedReference_apply, triangleRotatedReference_apply]
  exact (congrArg g (f.symm_apply_apply _)).symm

private theorem seamBasedMap_one (q : TrineLevel) (i : Fin 3) : seamBasedMap q i 1 = q.val := by
  have h := basedBoundary_eval i q (1 : Circle)
  rw [basedBoundary_one] at h
  exact (congrArg Subtype.val h).symm

/-- The marked representatives, rescaled at the seam, converge locally
uniformly on the actual ghost away from the node. -/
theorem seamGhostMaps_tendstoLocallyUniformlyOn (q : TrineLevel) (i : Fin 3)
    (r : ℕ → GhostRadius) (hr : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 1)) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ seamBasedMap q i ((ghostRadiusGauge (r n)).toFun z))
      (fun _ ↦ q.val) atTop puncturedClosedDisc := by
  let G := fun a : ℝ × ℂ ↦ seamBasedMap q i (collisionGaugeFormula a)
  have hG : TendstoLocallyUniformlyOn (fun n z ↦ G ((r n : ℝ),z))
      (fun _ ↦ q.val) atTop puncturedClosedDisc := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have hp : Tendsto (fun v : ℕ × ℂ ↦ ((r v.1 : ℝ), v.2))
        (atTop ×ˢ 𝓝[puncturedClosedDisc] z) (𝓝 (1,z)) :=
      (hr.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have hc : ContinuousAt G (1,z) :=
      (seamBasedMap_smooth q i).continuous.continuousAt.comp (continuousAt_formula_one hz.2)
    have ht := hc.tendsto.comp hp
    have he : G (1,z) = q.val := by simp only [G, formula_at_one hz.2, seamBasedMap_one]
    rw [he] at ht
    exact (tendsto_const_nhds.prodMk_nhds ht).mono_right (nhds_le_uniformity _)
  apply hG.congr
  intro n z _
  change seamBasedMap q i (collisionGaugeFormula ((r n : ℝ),z)) = _
  exact congrArg (seamBasedMap q i) (ghostRadiusGauge_apply (r n) z).symm

/-- The whole chart derivative tower converges on compact subsets of the
physical smooth locus of the seam root. -/
theorem seamGhostDerivatives_tendstoUniformlyOn (q : TrineLevel) (i : Fin 3)
    (r : ℕ → GhostRadius) (hr : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 1))
    (x : TrineProduct) (K : Set ℂ) (hK : IsCompact K)
    (hKS : K ⊆ puncturedClosedDisc ∩ (fun _ ↦ q.val) ⁻¹' (extChartAt triangleModel x).source)
    (k : ℕ) :
    TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (fun z ↦ extChartAt triangleModel x
        (seamBasedMap q i ((ghostRadiusGauge (r n)).toFun z)))
        puncturedClosedDisc)
      (iteratedFDerivWithin ℝ k (fun _ ↦ extChartAt triangleModel x q.val) puncturedClosedDisc)
      atTop K := by
  let D : Set (ℝ × ℂ) := {q | (1 : ℂ) - (q.1 : ℂ) * q.2 ≠ 0}
  let A := seamBasedMap q i ∘ collisionGaugeFormula
  let U := D ∩ A ⁻¹' (extChartAt triangleModel x).source
  let G := extChartAt triangleModel x ∘ A
  have hD : IsOpen D :=
    isOpen_compl_singleton.preimage (by fun_prop : Continuous (fun q : ℝ × ℂ ↦ (1 : ℂ) - (q.1 : ℂ) * q.2))
  have hF : ContDiffOn ℝ ∞ collisionGaugeFormula D := by
    have hc : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (q.1 : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hnum : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (q.1 : ℂ) - q.2) := hc.sub contDiff_snd
    have hden : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (1 : ℂ) - (q.1 : ℂ) * q.2) :=
      contDiff_const.sub (hc.mul contDiff_snd)
    have hne (q : ℝ × ℂ) (hq : q ∈ D) : (1 : ℂ) - (q.1 : ℂ) * q.2 ≠ 0 := hq
    unfold collisionGaugeFormula
    simp only [div_eq_mul_inv]
    exact hnum.contDiffOn.mul (hden.contDiffOn.fun_inv hne)
  have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) triangleModel ∞ A D :=
    (seamBasedMap_smooth q i).comp_contMDiffOn hF.contMDiffOn
  have hChart : IsOpen (extChartAt triangleModel x).source := by
    rw [extChartAt_source]
    exact (chartAt _ x).open_source
  have hU : IsOpen U := hA.continuousOn.isOpen_inter_preimage hD hChart
  have hG : ContDiffOn ℝ ∞ G U := by
    have hc : ContMDiffOn triangleModel
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ∞
        (fun y : TrineProduct ↦ extChartAt triangleModel x y)
        (extChartAt triangleModel x).source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact (hc.comp (hA.mono inter_subset_left) (fun _ hq ↦ hq.2)).contDiffOn
  have hS : UniqueDiffOn ℝ puncturedClosedDisc :=
    DiscAutomorphism.uniqueDiffOn_closedDisc.inter isOpen_compl_singleton
  have hKU (z : ℂ) (hz : z ∈ K) : (1,z) ∈ U := by
    have hzne : z ≠ (1 : ℂ) := (hKS hz).1.2
    refine ⟨?_, ?_⟩
    · simpa only [D, mem_ofPred_eq, Complex.ofReal_one, one_mul] using sub_ne_zero.mpr hzne.symm
    · simp only [mem_preimage, A, comp_apply]
      rw [formula_at_one hzne, seamBasedMap_one]
      exact (hKS hz).2
  have h := joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn hU hG hr hS hK
    (hKS.trans inter_subset_left) hKU k
  refine (h.congr (Eventually.of_forall fun n z hz ↦ ?_)).congr_right ?_
  · apply EqOn.iteratedFDerivWithin _ k ((hKS hz).1)
    intro y hy
    change extChartAt triangleModel x (seamBasedMap q i (collisionGaugeFormula ((r n : ℝ),y))) = _
    exact congrArg (extChartAt triangleModel x ∘ seamBasedMap q i) (ghostRadiusGauge_apply (r n) y).symm
  · intro z hz
    apply EqOn.iteratedFDerivWithin _ k ((hKS hz).1)
    intro y hy
    change extChartAt triangleModel x (seamBasedMap q i (collisionGaugeFormula (1,y))) = _
    rw [formula_at_one hy.2, seamBasedMap_one]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

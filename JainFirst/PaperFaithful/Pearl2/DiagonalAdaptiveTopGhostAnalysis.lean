module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopStableCollision
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseCollisionAnalysis
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopStableCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionAnalysis
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionGauge
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence

/-! Smooth-locus convergence to the top ghost with its literal based map. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryMarkCollision TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

private abbrev topMap (i : Fin 3) : ℂ → TrineProduct := (topCollisionDisc i).map.val

private theorem topMap_smooth (i : Fin 3) : ContMDiff 𝓘(ℝ, ℂ) triangleModel ∞ (topMap i) := by
  let g := triangleProjectiveRotation (basedRotation i p₃)
  let f := triangleProjectiveRotation (Incidence.normalizeRotation i)
  apply (g.contMDiff.comp (f.symm.contMDiff.comp (axialMap_smooth i))).congr
  intro z
  change (triangleRotatedReference i (basedRotation i p₃)).map.val z =
    g (f.symm ((triangleRotatedReference i (Incidence.normalizeRotation i)).map.val z))
  rw [triangleRotatedReference_apply, triangleRotatedReference_apply]
  exact (congrArg g (f.symm_apply_apply _)).symm

private theorem topMap_one (i : Fin 3) : topMap i 1 = (p₃).val := by
  have h := congrArg Subtype.val (topCollisionDisc_eval i)
  change topMap i ((topCollisionDisc i).mark 0 : ℂ) = (p₃).val at h
  rw [show ((topCollisionDisc i).mark 0 : ℂ) = 1 from
    triangleRotatedReference_mark i (basedRotation i p₃)] at h
  exact h

/-- The actual marked representatives, rescaled at the top collision,
converge locally uniformly away from the nodal source. -/
theorem topGhostRadiusMaps_tendstoLocallyUniformlyOn (i : Fin 3)
    (w : ℕ → ℝ) (r : ℕ → GhostRadius) (hr : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 1)) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ (topMarkedRepresentative i (w n)).map.val ((ghostRadiusGauge (r n)).toFun z))
      (fun _ ↦ (p₃).val) atTop puncturedClosedDisc := by
  let G := fun q : ℝ × ℂ ↦ topMap i (collisionGaugeFormula q)
  have hG : TendstoLocallyUniformlyOn (fun n z ↦ G ((r n : ℝ),z))
      (fun _ ↦ (p₃).val) atTop puncturedClosedDisc := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have hp : Tendsto (fun v : ℕ × ℂ ↦ ((r v.1 : ℝ), v.2))
        (atTop ×ˢ 𝓝[puncturedClosedDisc] z) (𝓝 (1,z)) :=
      (hr.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have hc : ContinuousAt G (1,z) :=
      (topMap_smooth i).continuous.continuousAt.comp (continuousAt_formula_one hz.2)
    have ht := hc.tendsto.comp hp
    have he : G (1,z) = (p₃).val := by simp only [G, formula_at_one hz.2, topMap_one]
    rw [he] at ht
    exact (tendsto_const_nhds.prodMk_nhds ht).mono_right (nhds_le_uniformity _)
  apply hG.congr
  intro n z hz
  change topMap i (collisionGaugeFormula ((r n : ℝ),z)) = _
  rw [← ghostRadiusGauge_apply]
  rfl

/-- All chart derivatives converge on compact sets of the native top ghost's
physical smooth source. -/
theorem topGhostRadiusDerivatives_tendstoUniformlyOn (i : Fin 3)
    (w : ℕ → ℝ) (r : ℕ → GhostRadius) (hr : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 1))
    (x : TrineProduct) (K : Set ℂ) (hK : IsCompact K)
    (hKS : K ⊆ puncturedClosedDisc ∩ (fun _ ↦ (p₃).val) ⁻¹' (extChartAt triangleModel x).source)
    (k : ℕ) :
    TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (fun z ↦ extChartAt triangleModel x
        ((topMarkedRepresentative i (w n)).map.val ((ghostRadiusGauge (r n)).toFun z)))
        puncturedClosedDisc)
      (iteratedFDerivWithin ℝ k (fun _ ↦ extChartAt triangleModel x (p₃).val) puncturedClosedDisc)
      atTop K := by
  let D : Set (ℝ × ℂ) := {q | (1 : ℂ) - (q.1 : ℂ) * q.2 ≠ 0}
  let A := topMap i ∘ collisionGaugeFormula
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
    (topMap_smooth i).comp_contMDiffOn hF.contMDiffOn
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
      rw [formula_at_one hzne, topMap_one]
      exact (hKS hz).2
  have h := joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn hU hG hr hS hK
    (hKS.trans inter_subset_left) hKU k
  refine (h.congr (Eventually.of_forall fun n z hz ↦ ?_)).congr_right ?_
  · apply EqOn.iteratedFDerivWithin _ k ((hKS hz).1)
    intro y hy
    change extChartAt triangleModel x (topMap i (collisionGaugeFormula ((r n : ℝ),y))) = _
    rw [← ghostRadiusGauge_apply]
    rfl
  · intro z hz
    apply EqOn.iteratedFDerivWithin _ k ((hKS hz).1)
    intro y hy
    change extChartAt triangleModel x (topMap i (collisionGaugeFormula (1,y))) = _
    rw [formula_at_one hy.2, topMap_one]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

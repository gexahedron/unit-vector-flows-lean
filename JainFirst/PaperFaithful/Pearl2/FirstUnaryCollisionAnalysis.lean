module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionGauge
public import JainFirst.PaperFaithful.Pearl2.JointSmoothConvergence
public import JainFirst.PaperFaithful.Pearl2.RegularityRepresentative
public import JainFirst.Floer.PolygonDataTransport
public import TauCeti.Geometry.Manifold.Complex.Analytic
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionGauge
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
import all JainFirst.Floer.Triangle

/-!
# Smooth convergence on the actual constant root

The explicit axial disc extends smoothly across the closed domain.
Pulling this extension through the collapsing Möbius family gives
compact convergence of all within derivatives in every target chart.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Iℂ" => 𝓘(ℂ, ℂ)

private abbrev axialMap (i : Fin 3) : ℂ → TrineProduct := (Incidence.axialDisc i).map.val

private theorem axialMap_smooth (i : Fin 3) : ContMDiff 𝓘(ℝ, ℂ) triangleModel ∞ (axialMap i) := by
  have hC : ContMDiff Iℂ ((Iℂ).prod ((Iℂ).prod Iℂ)) ∞ (rotatedTrineDisc i) :=
    (mdifferentiable_rotatedTrineDisc i).contMDiff
  have hR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TrineComplexCoordinates) ∞ (rotatedTrineDisc i) := by
    rw [← modelWithCornersSelf_prod (E := ℂ) (F := ℂ), ← modelWithCornersSelf_prod] at hC
    simpa only [modelWithCornersSelf_restrictScalars] using hC.restrictScalars ℝ
  have hriemann (q : RiemannTrineProduct) : triangleCoordinates.symm q = riemannTrineToRound q := by
    exact triangleCoordinates.injective ((triangleCoordinates.apply_symm_apply q).trans
      ((triangleCoordinates_apply (riemannTrineToRound q)).trans (riemannTrineToRound.symm_apply_apply q)).symm)
  have h := (triangleProjectiveRotation (Incidence.normalizeRotation i)).contMDiff.comp
    (triangleCoordinates.symm.contMDiff.comp hR)
  apply h.congr
  intro z
  change (triangleRotatedReference i (Incidence.normalizeRotation i)).map.val z =
    triangleProjectiveRotation (Incidence.normalizeRotation i)
    (triangleCoordinates.symm (rotatedTrineDisc i z))
  rw [hriemann, triangleRotatedReference_apply]

private theorem axialMap_one (i : Fin 3) : axialMap i 1 = (p₀).val := by
  have h₁ := congrArg Subtype.val (Incidence.axialBoundary_eval i (1 : Circle))
  rw [Incidence.axialBoundary_one] at h₁
  exact h₁.symm.trans (congrArg Subtype.val trineShearMorsePoint_zero).symm

/-- The physical source locus of either component in the one-node collision. -/
@[expose] def puncturedClosedDisc : Set ℂ := closedDisc ∩ {(1 : ℂ)}ᶜ

private theorem physical_eqOn_axial (i : Fin 3) (w : MinimumPhase) :
    EqOn (fromPhase i w).disc.map.val (axialMap i) closedDisc :=
  Incidence.triangleNormalizedDisc_eqOn_axial i

/-- The actual maps after the ghost reparametrization converge to the minimum on
the physical source away from the node. -/
theorem collision_maps_tendstoLocallyUniformlyOn (i : Fin 3) (upper : Bool) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ (fromPhase i (collisionPhase upper n)).disc.map.val ((collisionGauge n).toFun z))
      (fun _ ↦ (p₀).val) atTop puncturedClosedDisc := by
  let G := fun q : ℝ × ℂ ↦ axialMap i (collisionGaugeFormula q)
  have hG : TendstoLocallyUniformlyOn (fun n z ↦ G (collisionRadius n,z))
      (fun _ ↦ (p₀).val) atTop puncturedClosedDisc := by
    rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro z hz
    have hne : z ≠ (1 : ℂ) := hz.2
    have hp : Tendsto (fun v : ℕ × ℂ ↦ (collisionRadius v.1, v.2))
        (atTop ×ˢ 𝓝[puncturedClosedDisc] z) (𝓝 (1,z)) :=
      (radius_tendsto.comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have hGz : ContinuousAt G (1,z) :=
      (axialMap_smooth i).continuous.continuousAt.comp (continuousAt_formula_one hne)
    have ht := hGz.tendsto.comp hp
    have he : G (1,z) = (p₀).val := by simp only [G, formula_at_one hne, axialMap_one]
    rw [he] at ht
    exact (tendsto_const_nhds.prodMk_nhds ht).mono_right (nhds_le_uniformity _)
  apply hG.congr
  intro n z hz
  change axialMap i (collisionGaugeFormula (collisionRadius n,z)) = _
  rw [← collisionGauge_apply]
  exact (physical_eqOn_axial i _ ((collisionGauge n).mapsTo_closed hz.1)).symm

/-- All actual within derivatives after the ghost rescaling converge on compact
sets in the target chart where the minimum is visible. -/
theorem collision_derivatives_tendstoUniformlyOn (i : Fin 3) (upper : Bool) (x : TrineProduct)
    (K : Set ℂ) (hK : IsCompact K)
    (hKS : K ⊆ puncturedClosedDisc ∩ (fun _ ↦ (p₀).val) ⁻¹' (extChartAt triangleModel x).source)
    (k : ℕ) :
    TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (fun z ↦ extChartAt triangleModel x
        ((fromPhase i (collisionPhase upper n)).disc.map.val ((collisionGauge n).toFun z)))
        puncturedClosedDisc)
      (iteratedFDerivWithin ℝ k (fun _ ↦ extChartAt triangleModel x (p₀).val) puncturedClosedDisc)
      atTop K := by
  let D : Set (ℝ × ℂ) := {q | (1 : ℂ) - (q.1 : ℂ) * q.2 ≠ 0}
  let A := axialMap i ∘ collisionGaugeFormula
  let U := D ∩ A ⁻¹' (extChartAt triangleModel x).source
  let G := extChartAt triangleModel x ∘ A
  have hD : IsOpen D :=
    isOpen_compl_singleton.preimage (by fun_prop : Continuous (fun q : ℝ × ℂ ↦ (1 : ℂ) - (q.1 : ℂ) * q.2))
  have hF : ContDiffOn ℝ ∞ collisionGaugeFormula D := by
    have hf : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (q.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hnum : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (q.1 : ℂ) - q.2) := hf.sub contDiff_snd
    have hden : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ (1 : ℂ) - (q.1 : ℂ) * q.2) :=
      contDiff_const.sub (hf.mul contDiff_snd)
    have hne (q : ℝ × ℂ) (hq : q ∈ D) : (1 : ℂ) - (q.1 : ℂ) * q.2 ≠ 0 := hq
    unfold collisionGaugeFormula
    simp only [div_eq_mul_inv]
    exact hnum.contDiffOn.mul (hden.contDiffOn.fun_inv hne)
  have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) triangleModel ∞ A D :=
    (axialMap_smooth i).comp_contMDiffOn hF.contMDiffOn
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
      rw [formula_at_one hzne, axialMap_one]
      exact (hKS hz).2
  have h := joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn hU hG radius_tendsto hS hK
    (hKS.trans inter_subset_left) hKU k
  refine (h.congr (Eventually.of_forall fun n z hz ↦ ?_)).congr_right ?_
  · apply EqOn.iteratedFDerivWithin _ k ((hKS hz).1)
    intro y hy
    change extChartAt triangleModel x (axialMap i (collisionGaugeFormula (collisionRadius n,y))) = _
    rw [← collisionGauge_apply]
    exact congrArg (extChartAt triangleModel x)
      ((physical_eqOn_axial i _ ((collisionGauge n).mapsTo_closed hy.1)).symm)
  · intro z hz
    apply EqOn.iteratedFDerivWithin _ k ((hKS hz).1)
    intro y hy
    change extChartAt triangleModel x (axialMap i (collisionGaugeFormula (1,y))) = _
    rw [formula_at_one hy.2, axialMap_one]

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

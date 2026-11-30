module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamAnalysis
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseNativeConvergence
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamAnalysis
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamDisc
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionConvergence
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseNativeConvergence
import all JainFirst.PaperFaithful.Pearl2.TopUnaryFrames

/-! Native two-marked convergence to the physical stable seam at a fixed point. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryBoundaryTree (EdgeFlag edgeVertex)
open FirstUnaryMarkCollision FirstUnaryMorseBoundary TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

local notation "DiscSource" => ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc)

/-- Both distinct physical marks are retained over the normalized based disc. -/
def sharedSeamMarkedDisc (q : TrineLevel) (i : Fin 3) (w : MinimumPhase) :
    MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i) where
  map := (triangleRotatedReference i (basedRotation i q)).map
  class_eq := (triangleRotatedReference i (basedRotation i q)).class_eq
  mark := (phaseDisc i w.val w.property.1).mark

private theorem seam_flag_one (q : TrineLevel) (i : Fin 3) (upper : Bool) (e : EdgeFlag 1) :
    (seamFlag q i upper e : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  cases e with
  | inl j => cases upper <;> rfl
  | inr j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change ((triangleFirstMark : ℂ) : OnePoint ℂ) = _
    rw [firstMark_value]

private theorem seam_smoothLocus (q : TrineLevel) (i : Fin 3) (upper : Bool) (v : Fin 2) :
    (seamTree q i upper).smoothLocus v = puncturedClosedDisc := by
  have hsrc : (seamComponent q i v).source = DiscSource := by fin_cases v <;> rfl
  ext z
  change ((z : OnePoint ℂ) ∈ (seamComponent q i v).source ∧
    ∀ e : EdgeFlag 1, edgeVertex (fun _ ↦ 0) e = v →
      (z : OnePoint ℂ) ≠ (seamFlag q i upper e : OnePoint ℂ)) ↔ _
  rw [hsrc]
  constructor
  · rintro ⟨⟨y, hy, he⟩, hn⟩
    have hz : z ∈ closedDisc := OnePoint.coe_injective he ▸ hy
    refine ⟨hz, fun heq ↦ ?_⟩
    have hf (e : EdgeFlag 1) : (z : OnePoint ℂ) = (seamFlag q i upper e : OnePoint ℂ) :=
      (congrArg ((↑) : ℂ → OnePoint ℂ) heq).trans (seam_flag_one q i upper e).symm
    fin_cases v
    · exact hn (.inl 0) rfl (hf _)
    · exact hn (.inr 0) rfl (hf _)
  · rintro ⟨hz, hn⟩
    refine ⟨⟨z, hz, rfl⟩, fun e _ he ↦ ?_⟩
    exact hn (OnePoint.coe_injective (he.trans (seam_flag_one q i upper e)))

private theorem seam_first_mark (q : TrineLevel) (i : Fin 3) (upper : Bool) :
    (sharedSeamDisc q i upper).tree.mark.val = ((-1 : ℂ) : OnePoint ℂ) := by
  cases upper <;> rfl

private theorem seam_second_mark (q : TrineLevel) (i : Fin 3) (upper : Bool) :
    (sharedSeamDisc q i upper).secondMark.val = ((ghostInputPosition upper : ℂ) : OnePoint ℂ) := by
  cases upper <;> rfl

/-- The actual maps and both ordered marks have the native stable limit.
The whole sphere gauges, all within derivatives, energy and integral
class are retained at the chosen physical attaching point. -/
theorem sharedSeamGromovConverges (q : TrineLevel) (i : Fin 3) (w : ℕ → MinimumPhase) (upper : Bool)
    (hside : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (h : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    TwoMarkedDiscGromovConverges
      (fun n ↦ (sharedSeamMarkedDisc q i (w n)).map.val)
      (fun n j ↦ (sharedSeamMarkedDisc q i (w n)).mark j) (sharedSeamDisc q i upper) := by
  let r (n : ℕ) := phaseGhostRadius (w n)
  have hr : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 1) := phaseGhostRadius_tendsto w h
  refine ⟨phaseGauges r, fun v _ n ↦ phaseGauges_disc r v n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v S _ hS
    change S ⊆ (seamTree q i upper).smoothLocus v at hS
    rw [seam_smoothLocus] at hS
    exact Eventually.of_forall (fun n z hz ↦ by
      rw [← phaseGauges_disc r v n]
      exact ⟨(z : OnePoint ℂ), ⟨z, (hS hz).1, rfl⟩, rfl⟩)
  · intro v
    change Fin 2 at v
    rw [show (sharedSeamDisc q i upper).tree.smoothLocus v = puncturedClosedDisc from seam_smoothLocus q i upper v]
    fin_cases v
    · have he (n : ℕ) : EqOn (fun z : ℂ ↦ seamBasedMap q i
          (((phaseGauges r (0 : Fin 2) n) (z : OnePoint ℂ)).elim 0 id))
          (fun z ↦ seamBasedMap q i ((ghostRadiusGauge (r n)).toFun z)) puncturedClosedDisc := by
        intro z hz
        change seamBasedMap q i ((ghostRadiusSphereGauge (r n) (z : OnePoint ℂ)).elim 0 id) = _
        rw [ghostRadiusSphereGauge_disc (r n) hz.1]
        rfl
      refine ⟨(seamGhostMaps_tendstoLocallyUniformlyOn q i r hr).congr (fun n ↦ (he n).symm), ?_⟩
      intro x S hS hsub k
      have hc (n : ℕ) : EqOn (fun z ↦ extChartAt triangleModel x
          (seamBasedMap q i ((ghostRadiusGauge (r n)).toFun z)))
          (fun z ↦ extChartAt triangleModel x (seamBasedMap q i
            (((phaseGauges r (0 : Fin 2) n) (z : OnePoint ℂ)).elim 0 id))) puncturedClosedDisc :=
        fun _ hz ↦ congrArg (extChartAt triangleModel x) ((he n hz).symm)
      exact (seamGhostDerivatives_tendstoUniformlyOn q i r hr x S hS hsub k).congr
        (Eventually.of_forall fun n _ hz ↦ ((hc n).iteratedFDerivWithin k) (hsub hz).1)
    · constructor
      · apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
        apply FirstUnaryNativeConvergence.tendstoUniformlyOn_of_eqOn
        intro n z hz
        change seamBasedMap q i z = (triangleNormalizedDisc i q).map.val z
        exact (normalizedDisc_eqOn_based i q hz.1).symm
      · intro x S _ hS k
        apply FirstUnaryNativeConvergence.tendstoUniformlyOn_of_eqOn
        intro n z hz
        have he : EqOn (extChartAt triangleModel x ∘ seamBasedMap q i)
            (extChartAt triangleModel x ∘ fun w : ℂ ↦ (triangleNormalizedDisc i q).map.val w)
            puncturedClosedDisc :=
          fun t ht ↦ congrArg (extChartAt triangleModel x) ((normalizedDisc_eqOn_based i q ht.1).symm)
        exact (he.iteratedFDerivWithin k) (hS hz).1
  · intro j
    change Fin 1 at j
    have h₀ : ((sharedSeamDisc q i upper).tree.flag (.inl j) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
      seam_flag_one q i upper (.inl j)
    have h₁ : ((sharedSeamDisc q i upper).tree.flag (.inr j) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
      seam_flag_one q i upper (.inr j)
    rw [h₀, h₁]
    obtain rfl : j = 0 := Subsingleton.elim _ _
    constructor <;> intro S hS havoid U hU
    · change ∀ᶠ n : ℕ in atTop, MapsTo (fun z ↦ (ghostRadiusSphereGauge (r n)).symm z) S U
      exact (ghostRadiusSphereGauge_collapses r hr S hS havoid U hU).mono (fun n hn z hz ↦ by
        change (ghostRadiusSphereGauge (r n)).symm z ∈ U
        exact (ghostRadiusSphereGauge_inv (r n) z).symm ▸ hn hz)
    · exact ghostRadiusSphereGauge_collapses r hr S hS havoid U hU
  · rw [seam_first_mark]
    apply tendsto_const_nhds.congr
    intro n
    have hm : ((sharedSeamMarkedDisc q i (w n)).mark 0 : ℂ) = 1 := by
      change (triangleFirstMark : ℂ) = 1
      exact firstMark_value
    change ((-1 : ℂ) : OnePoint ℂ) = (phaseGauges r (0 : Fin 2) n).symm
      (((sharedSeamMarkedDisc q i (w n)).mark 0 : ℂ) : OnePoint ℂ)
    rw [hm, phaseGauges_inv_on_disc r n (show (1 : ℂ) ∈ closedDisc from by simp)]
    have hh := (ghostRadiusGauge (r n)).inverse.1 (by simp : (-1 : ℂ) ∈ closedDisc)
    rw [ghostRadiusGauge_neg_one] at hh
    exact congrArg ((↑) : ℂ → OnePoint ℂ) hh.symm
  · rw [seam_second_mark]
    apply tendsto_const_nhds.congr'
    refine (actual_collision_gauge_eventually w upper hside h).mono fun n hn ↦ ?_
    have hm : ((sharedSeamMarkedDisc q i (w n)).mark 1 : ℂ) = (w n).val :=
      phaseDisc_mark_one i (w n).val (w n).property.1
    change ((ghostInputPosition upper : ℂ) : OnePoint ℂ) =
      (phaseGauges r (0 : Fin 2) n).symm (((sharedSeamMarkedDisc q i (w n)).mark 1 : ℂ) : OnePoint ℂ)
    rw [hm, phaseGauges_inv_on_disc r n (sphere_subset_closedBall (w n).val.property)]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) hn.symm
  · apply tendsto_const_nhds.congr
    intro n
    rw [FirstUnaryStableTree.energy_eq_relativeArea, sharedSeamDisc_class, j0R4_triangleDisc_area_eq_relativeArea,
      (sharedSeamMarkedDisc q i (w n)).class_eq]
  · exact Eventually.of_forall (fun n ↦ ((sharedSeamMarkedDisc q i (w n)).class_eq).trans
      (sharedSeamDisc_class q i upper).symm)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

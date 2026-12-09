module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseSphereGauges
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseCollisionAnalysis
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionConvergence
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumTopology
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionConvergence
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

/-!
# Native Gromov convergence for every colliding phase sequence

The whole-sphere transition maps, ordered marks, within derivatives,
integral class and actual half-rays are all recorded for arbitrary
approaches in a fixed sector.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryMorseBoundary FirstUnaryBoundaryTree FirstUnaryCarrier
open TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "DiscSource" => ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc)

private def phaseGauges (r : ℕ → GhostRadius) (v : Fin 2) (n : ℕ) : SphereAutomorphism :=
  Fin.cases (ghostRadiusSphereGauge (r n)) (fun _ ↦ Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) v

private theorem phaseGauges_disc (r : ℕ → GhostRadius) (v : Fin 2) (n : ℕ) :
    (phaseGauges r v n) '' DiscSource = DiscSource := by
  fin_cases v
  · exact ghostRadiusSphereGauge_image_disc (r n)
  · exact Set.image_id _

private theorem phaseGauges_inv_on_disc (r : ℕ → GhostRadius) (n : ℕ) {z : ℂ} (hz : z ∈ closedDisc) :
    (phaseGauges r 0 n).symm (z : OnePoint ℂ) = ((ghostRadiusGauge (r n)).invFun z : OnePoint ℂ) := by
  change (ghostRadiusSphereGauge (r n)).symm (z : OnePoint ℂ) = _
  rw [ghostRadiusSphereGauge_inv, ghostRadiusSphereGauge_disc (r n) hz, ghostRadiusGauge_inv]

/-- Every sequence of actual configurations in a fixed collision sector
has the physical two-marked stable ghost limit. -/
theorem actual_collision_gromov_limit_of_phaseSector
    (i : Fin 3) (w : ℕ → MinimumPhase) (upper : Bool)
    (hsector : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    TwoMarkedDiscGromovConverges
      (fun n ↦ (fromPhase i (w n)).disc.map.val)
      (fun n j ↦ (fromPhase i (w n)).disc.mark j) (target i upper) := by
  let r (n : ℕ) := phaseGhostRadius (w n)
  have hr : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 1) := phaseGhostRadius_tendsto w hlim
  refine ⟨phaseGauges r, fun v _ n ↦ phaseGauges_disc r v n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v S _ hS
    rw [show (target i upper).tree.smoothLocus v = puncturedClosedDisc from smoothLocus_eq i upper v] at hS
    exact Eventually.of_forall (fun n z hz ↦ by
      rw [← phaseGauges_disc r v n]
      exact ⟨(z : OnePoint ℂ), ⟨z, (hS hz).1, rfl⟩, rfl⟩)
  · intro v
    change Fin 2 at v
    rw [show (target i upper).tree.smoothLocus v = puncturedClosedDisc from smoothLocus_eq i upper v]
    fin_cases v
    · have he (n : ℕ) : EqOn (fun z : ℂ ↦ (fromPhase i (w n)).disc.map.val
          (((phaseGauges r (0 : Fin 2) n) (z : OnePoint ℂ)).elim 0 id))
          (fun z ↦ (fromPhase i (w n)).disc.map.val ((ghostRadiusGauge (r n)).toFun z))
          puncturedClosedDisc := by
        intro z hz
        change (fromPhase i (w n)).disc.map.val
          ((ghostRadiusSphereGauge (r n) (z : OnePoint ℂ)).elim 0 id) = _
        rw [ghostRadiusSphereGauge_disc (r n) hz.1]
        rfl
      refine ⟨(ghostRadiusMaps_tendstoLocallyUniformlyOn i w r hr).congr (fun n ↦ (he n).symm), ?_⟩
      intro x S hcompact hS k
      have hc (n : ℕ) : EqOn (fun z ↦ extChartAt triangleModel x
          ((fromPhase i (w n)).disc.map.val ((ghostRadiusGauge (r n)).toFun z)))
          (fun z ↦ extChartAt triangleModel x ((fromPhase i (w n)).disc.map.val
            (((phaseGauges r (0 : Fin 2) n) (z : OnePoint ℂ)).elim 0 id))) puncturedClosedDisc :=
        fun _ hz ↦ congrArg (extChartAt triangleModel x) ((he n hz).symm)
      exact (ghostRadiusDerivatives_tendstoUniformlyOn i w r hr x S hcompact hS k).congr
        (Eventually.of_forall fun n _ hz ↦
          ((hc n).iteratedFDerivWithin k) (hS hz).1)
    · constructor
      · apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
        apply FirstUnaryNativeConvergence.tendstoUniformlyOn_of_eqOn
        intro n z _
        change (fromPhase i (w n)).disc.map.val z = (normalizedRaw i).disc.map.val z
        rw [phase_map_eq]
      · intro x S _ _ k
        apply FirstUnaryNativeConvergence.tendstoUniformlyOn_of_eqOn
        intro n z _
        have hmap : (fun t : ℂ ↦ (fromPhase i (w n)).disc.map.val t) =
            (fun t : ℂ ↦ (normalizedRaw i).disc.map.val t) := by
          funext t
          rw [phase_map_eq]
        change iteratedFDerivWithin ℝ k (extChartAt triangleModel x ∘
          (fun t : ℂ ↦ (fromPhase i (w n)).disc.map.val t)) puncturedClosedDisc z =
          iteratedFDerivWithin ℝ k (extChartAt triangleModel x ∘
            (fun t : ℂ ↦ (normalizedRaw i).disc.map.val t)) puncturedClosedDisc z
        rw [hmap]
  · intro j
    change Fin 1 at j
    have h₁ : ((target i upper).tree.flag (.inl j) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
      flag_at_one i upper (.inl j)
    have h₂ : ((target i upper).tree.flag (.inr j) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
      flag_at_one i upper (.inr j)
    rw [h₁, h₂]
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    constructor <;> intro S hS havoid U hU
    · change ∀ᶠ n : ℕ in atTop, MapsTo (fun z ↦ (ghostRadiusSphereGauge (r n)).symm z) S U
      exact (ghostRadiusSphereGauge_collapses r hr S hS havoid U hU).mono (fun n hn z hz ↦ by
        change (ghostRadiusSphereGauge (r n)).symm z ∈ U
        exact (ghostRadiusSphereGauge_inv (r n) z).symm ▸ hn hz)
    · exact ghostRadiusSphereGauge_collapses r hr S hS havoid U hU
  · rw [root_mark_val]
    apply tendsto_const_nhds.congr
    intro n
    change ((-1 : ℂ) : OnePoint ℂ) = (phaseGauges r (0 : Fin 2) n).symm
      (((fromPhase i (w n)).disc.mark 0 : ℂ) : OnePoint ℂ)
    rw [first_phase_mark, phaseGauges_inv_on_disc r n (show (1 : ℂ) ∈ closedDisc from by simp)]
    have h := (ghostRadiusGauge (r n)).inverse.1 (by simp : (-1 : ℂ) ∈ closedDisc)
    rw [ghostRadiusGauge_neg_one] at h
    exact congrArg ((↑) : ℂ → OnePoint ℂ) h.symm
  · rw [second_mark_val]
    apply tendsto_const_nhds.congr'
    refine (actual_collision_gauge_eventually w upper hsector hlim).mono fun n hn ↦ ?_
    change ((ghostInputPosition upper : ℂ) : OnePoint ℂ) =
      (phaseGauges r 0 n).symm (((phaseDisc i (w n).val
        (w n).property.1).mark 1 : ℂ) : OnePoint ℂ)
    rw [phaseDisc_mark_one, phaseGauges_inv_on_disc r n
      (sphere_subset_closedBall (w n).val.property)]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) hn.symm
  · apply tendsto_const_nhds.congr
    intro n
    rw [target_energy_eq, j0R4_triangleDisc_area_eq_relativeArea,
      (fromPhase i (w n)).disc.class_eq]
  · exact Eventually.of_forall (fun n ↦ ((fromPhase i (w n)).disc.class_eq).trans
      (target_relClass i upper).symm)

/-- Both actual exterior rays reach the collided binary piece. The input
convergence is compact-open on the entire closed half-ray. -/
theorem actual_collision_curves_of_phaseSector (i : Fin 3) (w : ℕ → MinimumPhase)
    (upper : Bool) (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    (∀ n, (fromPhase i (w n)).output.curve = MinimumY.minimum.output.curve) ∧
    ∃ v : C(Ici (0 : ℝ), TrineLevel),
      ⇑v = (MinimumY.minimum.input (nodeSlot upper).rev).curve ∧
      Tendsto (fun n ↦ (fromPhase i (w n)).observation.2.2) atTop (𝓝 v) := by
  have hbase : Incidence.axialBoundary i (1 : Circle) = p₀ :=
    (Incidence.axialBoundary_one i).trans trineShearMorsePoint_zero.symm
  have hstart := (continuous_axialBoundary i).continuousAt.tendsto.comp hlim
  rw [hbase] at hstart
  refine ⟨fun n ↦ ?_, flowPath (Ici 0) p₀, by funext t; rfl, ?_⟩
  · exact FirstUnaryCarrier.Raw.ray_curve_eq_of_node_eq
      ((phaseDisc_eval_zero i (w n).val (w n).property.1).trans trineShearMorsePoint_zero.symm)
      isPreconnected_Iic (fromPhase i (w n)).output MinimumY.minimum.output
  · have h := (flowPath (Ici 0)).continuous.continuousAt.tendsto.comp hstart
    refine h.congr (fun n ↦ ?_)
    change flowPath (Ici 0) (Incidence.axialBoundary i (w n).val) =
      flowPath (Ici 0) (markedEval (phaseDisc i (w n).val (w n).property.1) 1)
    rw [phaseDisc_eval_one]

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

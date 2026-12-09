module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopGhostAnalysis
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseNativeConvergence
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopStableCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryPhaseNativeConvergence
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryNativeConvergence
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier
import all JainFirst.Floer.StableDiscs

/-! Literal two-marked Gromov convergence at the top of the fixed round profile. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped Classical ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryBoundaryTree (EdgeFlag edgeVertex)
open FirstUnaryMarkCollision FirstUnaryMorseBoundary HighUnary MiddleUnary TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "DiscSource" => ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc)

private theorem top_flag_at_one (i : Fin 3) (e : EdgeFlag 1) :
    (topFlag i e : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
  cases e with
  | inl j =>
    change ((triangleFirstMark : ℂ) : OnePoint ℂ) = _
    rw [firstMark_value]
  | inr j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change ((triangleFirstMark : ℂ) : OnePoint ℂ) = _
    rw [firstMark_value]

private theorem top_component_source (i : Fin 3) (v : Fin 2) : (topComponent i v).source = DiscSource := by
  fin_cases v <;> rfl

private theorem top_smoothLocus_eq (i : Fin 3) (upper : Bool) (v : Fin 2) :
    (topCollisionTarget i upper).tree.smoothLocus v = puncturedClosedDisc := by
  ext z
  change ((z : OnePoint ℂ) ∈ (topComponent i v).source ∧
    ∀ e : EdgeFlag 1, edgeVertex (fun _ ↦ 0) e = v →
      (z : OnePoint ℂ) ≠ (topFlag i e : OnePoint ℂ)) ↔ _
  rw [top_component_source]
  constructor
  · rintro ⟨⟨y, hy, he⟩, hn⟩
    have hz : z ∈ closedDisc := OnePoint.coe_injective he ▸ hy
    refine ⟨hz, fun heq ↦ ?_⟩
    have hf (e : EdgeFlag 1) : (z : OnePoint ℂ) = (topFlag i e : OnePoint ℂ) :=
      (congrArg ((↑) : ℂ → OnePoint ℂ) heq).trans (top_flag_at_one i e).symm
    fin_cases v
    · exact hn (.inl 0) rfl (hf _)
    · exact hn (.inr 0) rfl (hf _)
  · rintro ⟨hz, hn⟩
    refine ⟨⟨z, hz, rfl⟩, fun e _ he ↦ ?_⟩
    exact hn (OnePoint.coe_injective (he.trans (top_flag_at_one i e)))

private theorem topMark_zero (i : Fin 3) (s : ℝ) :
    ((topMarkedRepresentative i s).mark 0 : ℂ) = (sourcePhase s : ℂ) := by
  unfold topMarkedRepresentative swapDisc triangleTwoMarkedDisc
  rfl

private theorem topMark_one (i : Fin 3) (s : ℝ) :
    ((topMarkedRepresentative i s).mark 1 : ℂ) = 1 := by
  change (triangleFirstMark : ℂ) = 1
  exact firstMark_value

private theorem topCollisionTarget_energy (i : Fin 3) (upper : Bool) :
    (topCollisionTarget i upper).tree.energy trineProductForm = trineRelativeArea (trineDiagonalBasis i) := by
  rw [FirstUnaryStableTree.energy_eq_relativeArea, topCollisionTarget_class]

private theorem topCollisionGromov_of_phaseSector (i : Fin 3) (s : ℕ → ℝ) (w : ℕ → MinimumPhase)
    (upper : Bool) (hphase : ∀ᶠ n in atTop, (w n).val = sourcePhase (s n))
    (hsector : ∀ᶠ n in atTop, phaseSector (w n) = upper)
    (hlim : Tendsto (fun n ↦ (w n).val) atTop (𝓝 (1 : Circle))) :
    TwoMarkedDiscGromovConverges
      (fun n ↦ (topMarkedRepresentative i (s n)).map.val)
      (fun n j ↦ (topMarkedRepresentative i (s n)).mark j) (topCollisionTarget i upper) := by
  let r (n : ℕ) := phaseGhostRadius (w n)
  have hr : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 1) := phaseGhostRadius_tendsto w hlim
  refine ⟨phaseGauges r, fun v _ n ↦ phaseGauges_disc r v n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v S _ hS
    rw [top_smoothLocus_eq i upper v] at hS
    exact Eventually.of_forall (fun n z hz ↦ by
      rw [← phaseGauges_disc r v n]
      exact ⟨(z : OnePoint ℂ), ⟨z, (hS hz).1, rfl⟩, rfl⟩)
  · intro v
    change Fin 2 at v
    rw [top_smoothLocus_eq i upper v]
    fin_cases v
    · have he (n : ℕ) : EqOn (fun z : ℂ ↦ (topMarkedRepresentative i (s n)).map.val
          (((phaseGauges r (0 : Fin 2) n) (z : OnePoint ℂ)).elim 0 id))
          (fun z ↦ (topMarkedRepresentative i (s n)).map.val ((ghostRadiusGauge (r n)).toFun z))
          puncturedClosedDisc := by
        intro z hz
        change (topMarkedRepresentative i (s n)).map.val
          ((ghostRadiusSphereGauge (r n) (z : OnePoint ℂ)).elim 0 id) = _
        rw [ghostRadiusSphereGauge_disc (r n) hz.1]
        rfl
      refine ⟨(topGhostRadiusMaps_tendstoLocallyUniformlyOn i s r hr).congr (fun n ↦ (he n).symm), ?_⟩
      intro x S hcompact hS k
      have hc (n : ℕ) : EqOn (fun z ↦ extChartAt triangleModel x
          ((topMarkedRepresentative i (s n)).map.val ((ghostRadiusGauge (r n)).toFun z)))
          (fun z ↦ extChartAt triangleModel x ((topMarkedRepresentative i (s n)).map.val
            (((phaseGauges r (0 : Fin 2) n) (z : OnePoint ℂ)).elim 0 id))) puncturedClosedDisc :=
        fun _ hz ↦ congrArg (extChartAt triangleModel x) ((he n hz).symm)
      exact (topGhostRadiusDerivatives_tendstoUniformlyOn i s r hr x S hcompact hS k).congr
        (Eventually.of_forall fun n _ hz ↦ ((hc n).iteratedFDerivWithin k) (hS hz).1)
    · constructor
      · apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
        exact FirstUnaryNativeConvergence.tendstoUniformlyOn_of_eqOn (fun n z hz ↦ rfl)
      · intro x S _ _ k
        exact FirstUnaryNativeConvergence.tendstoUniformlyOn_of_eqOn (fun n z hz ↦ rfl)
  · intro j
    change Fin 1 at j
    have h₁ : ((topCollisionTarget i upper).tree.flag (.inl j) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
      top_flag_at_one i (.inl j)
    have h₂ : ((topCollisionTarget i upper).tree.flag (.inr j) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) :=
      top_flag_at_one i (.inr j)
    rw [h₁, h₂]
    obtain rfl : j = 0 := Subsingleton.elim _ _
    constructor <;> intro S hS havoid U hU
    · change ∀ᶠ n : ℕ in atTop, MapsTo (fun z ↦ (ghostRadiusSphereGauge (r n)).symm z) S U
      exact (ghostRadiusSphereGauge_collapses r hr S hS havoid U hU).mono (fun n hn z hz ↦ by
        change (ghostRadiusSphereGauge (r n)).symm z ∈ U
        exact (ghostRadiusSphereGauge_inv (r n) z).symm ▸ hn hz)
    · exact ghostRadiusSphereGauge_collapses r hr S hS havoid U hU
  · change Tendsto (fun n ↦ (phaseGauges r 0 n).symm
        (((topMarkedRepresentative i (s n)).mark 0 : ℂ) : OnePoint ℂ)) atTop
        (𝓝 (((ghostInputPosition upper : discBoundary) : ℂ) : OnePoint ℂ))
    apply tendsto_const_nhds.congr'
    filter_upwards [actual_collision_gauge_eventually w upper hsector hlim, hphase] with n hn hp
    rw [topMark_zero, ← hp, phaseGauges_inv_on_disc r n (sphere_subset_closedBall (w n).val.property)]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) hn.symm
  · change Tendsto (fun n ↦ (phaseGauges r 0 n).symm
        (((topMarkedRepresentative i (s n)).mark 1 : ℂ) : OnePoint ℂ)) atTop
        (𝓝 ((-1 : ℂ) : OnePoint ℂ))
    apply tendsto_const_nhds.congr
    intro n
    rw [topMark_one, phaseGauges_inv_on_disc r n (show (1 : ℂ) ∈ closedDisc from by simp)]
    have h := (ghostRadiusGauge (r n)).inverse.1 (by simp : (-1 : ℂ) ∈ closedDisc)
    rw [ghostRadiusGauge_neg_one] at h
    exact congrArg ((↑) : ℂ → OnePoint ℂ) h.symm
  · apply tendsto_const_nhds.congr
    intro n
    rw [topCollisionTarget_energy, j0R4_triangleDisc_area_eq_relativeArea,
      (topMarkedRepresentative i (s n)).class_eq]
  · exact Eventually.of_forall (fun n ↦ (topMarkedRepresentative i (s n)).class_eq.trans
      (topCollisionTarget_class i upper).symm)

private def topGhostPhase (s : ℝ) : MinimumPhase :=
  if h : sourcePhase s ≠ -1 then ⟨sourcePhase s, sourcePhase_ne_one s, h⟩ else collisionPhase false 0

private theorem topGhostPhase_eq (s : ℝ) (hs : s ≠ 0) : (topGhostPhase s).val = sourcePhase s := by
  have h : sourcePhase s ≠ -1 := by
    intro he
    have hv := congrArg (fun w : Circle ↦ (w : ℂ).im) he
    change (2 * s) / (s ^ 2 + 1) = 0 at hv
    have hn := (div_eq_iff (phaseDen_pos s).ne').1 hv
    exact hs (by linarith only [hn])
  simp [topGhostPhase, h]

private theorem topGhostPhase_im (s : ℝ) (hs : s ≠ 0) :
    ((topGhostPhase s).val : ℂ).im = (2 * s) / (s ^ 2 + 1) := by
  rw [topGhostPhase_eq s hs]
  rfl

/-- Both top collision ends have literal stable two-marked Gromov limits,
including the retained one-marked bead and the full integral diagonal class. -/
theorem topCollisionGromov_of_tendsto_infinite (i : Fin 3) (s : ℕ → ℝ) (upper : Bool)
    (h : Tendsto s atTop (if upper then atTop else atBot)) :
    TwoMarkedDiscGromovConverges
      (fun n ↦ (topMarkedRepresentative i (s n)).map.val)
      (fun n j ↦ (topMarkedRepresentative i (s n)).mark j) (topCollisionTarget i upper) := by
  let w n := topGhostPhase (s n)
  have hsource : Tendsto (fun n ↦ sourcePhase (s n)) atTop (𝓝 (1 : Circle)) := by
    cases upper
    · exact sourcePhase_tendsto_top_collision_left.comp h
    · exact sourcePhase_tendsto_top_collision_right.comp h
  have hsign : (∀ᶠ n in atTop, (w n).val = sourcePhase (s n) ∧ phaseSector (w n) = upper) := by
    cases upper
    · filter_upwards [h.eventually (eventually_lt_atBot (0 : ℝ))] with n hn
      have hs : s n < 0 := hn
      refine ⟨topGhostPhase_eq _ hs.ne, Bool.eq_false_iff.mpr fun he ↦ ?_⟩
      have hp := (phaseSector_eq_true_iff (w n)).1 he
      rw [topGhostPhase_im _ hs.ne] at hp
      exact hp.not_gt (div_neg_of_neg_of_pos (by linarith only [hs]) (phaseDen_pos _))
    · filter_upwards [h.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
      have hs : 0 < s n := hn
      refine ⟨topGhostPhase_eq _ hs.ne', (phaseSector_eq_true_iff (w n)).2 ?_⟩
      rw [topGhostPhase_im _ hs.ne']
      exact div_pos (by linarith only [hs]) (phaseDen_pos _)
  exact topCollisionGromov_of_phaseSector i s w upper (hsign.mono fun _ he ↦ he.1)
    (hsign.mono fun _ he ↦ he.2) (hsource.congr' (hsign.mono fun _ he ↦ he.1.symm))

/-- The stable tree and both physical exterior ray limits retain the same
adapted field and the two actual ordered attachments. -/
theorem topCollisionNativeLimit (i : Fin 3) (s : ℕ → ℝ) (upper : Bool)
    (h : Tendsto s atTop (if upper then atTop else atBot)) :
    TwoMarkedDiscGromovConverges
      (fun n ↦ (topMarkedRepresentative i (s n)).map.val)
      (fun n j ↦ (topMarkedRepresentative i (s n)).mark j) (topCollisionTarget i upper) ∧
    Tendsto (fun n ↦ AdaptiveMinimum.adaptiveRay (Iic (0 : ℝ)) ((upperOrbit i (s n)).eval 0))
      atTop (𝓝 (AdaptiveMinimum.adaptiveRay (Iic 0) (topCollisionTarget i upper).tree.eval)) ∧
    ∀ n, AdaptiveMinimum.adaptiveRay (Ici (0 : ℝ)) ((upperOrbit i (s n)).eval 1) =
      AdaptiveMinimum.adaptiveRay (Ici 0) (topCollisionTarget i upper).evalSecond := by
  refine ⟨topCollisionGromov_of_tendsto_infinite i s upper h, ?_, ?_⟩
  · rw [(topCollisionTarget_eval i upper).1]
    cases upper
    · exact (upperOrbit_outputRay_tendsto_top_collision i).1.comp h
    · exact (upperOrbit_outputRay_tendsto_top_collision i).2.comp h
  · intro n
    rw [upperOrbit_exterior, (topCollisionTarget_eval i upper).2]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

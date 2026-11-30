module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonObservation
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonNativeDiscLimit
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonY
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopFiniteSectors
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonObservation
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentBeads
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopObservation
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopStableCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-! Native disc and ray limits give the two cuts on the shared data. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision HighUnary MiddleUnary TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "I⁺" => Ici (0 : ℝ)
local notation "I⁻" => Iic (0 : ℝ)

theorem topCommonMinimumY_input_curve (t : I⁺) :
    topCommonMinimumY.externalInput.curve t = topCommonRayMap I⁺ (1, p₃) t := by
  rw [topCommonRayMap_apply]
  apply TopCommonHalfTrajectory.curve_eq_transport isPreconnected_Ici
  exact topCommonTrineEquiv_endpoint.symm

theorem topCommonMinimumY_output_curve (t : I⁻) :
    topCommonMinimumY.externalOutput.curve t = topCommonRayMap I⁻ (1, p₃) t := by
  rw [topCommonRayMap_apply]
  apply TopCommonHalfTrajectory.curve_eq_transport isPreconnected_Iic
  exact topCommonTrineEquiv_endpoint.symm

theorem topCommonMinimumY_inserted_curve (t : I⁺) :
    topCommonMinimumY.insertedInput.curve t = p₀ :=
  trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 0) t.val

theorem topCommonNullaryOutput_constant (i : Fin 3) (t : I⁻) :
    (TriangleNullaryCarrier.normalizedRaw i).output.curve t = p₀ := by
  rw [← topAttachment_right_nullary_ray]
  have ht : t.val ≤ 0 := t.property
  exact topAttachmentCurve_right _ (by linarith only [ht])

/-- The actual moving disc and both exterior rays converge together.
The normalized positive component is the literal minimum nullary bead. -/
theorem topCommonNativeCollision (i : Fin 3) (s : ℕ → TopPhaseFibre i) (upper : Bool)
    (h : Tendsto (fun n ↦ (s n).val) atTop (if upper then atTop else atBot)) :
    TwoMarkedDiscGromovConverges
        (fun n ↦ (topCommonMarkedDisc i (s n).val).map.val)
        (fun n j ↦ (topCommonMarkedDisc i (s n).val).mark j) (target i upper) ∧
    Tendsto (fun n ↦ (topCommonObservation i (s n)).2.2.2.2) atTop
      (𝓝 (topCommonRayMap I⁺ (1, p₃))) ∧
    Tendsto (fun n ↦ (topCommonObservation i (s n)).2.2.2.1) atTop
      (𝓝 (topCommonRayMap I⁻ (1, p₃))) ∧
    (target i upper).tree.eval = topCommonMinimumY.node ∧
    (target i upper).evalSecond = topCommonMinimumY.node ∧
    (target i upper).tree.component 1 = .disc (TriangleNullaryCarrier.normalizedRaw i).disc.map := by
  obtain ⟨hi, ho⟩ := topCommonNativeRayLimits i (fun n ↦ (s n).val) upper h
  obtain ⟨h₀, h₁⟩ := target_eval_minimum i upper
  exact ⟨topCommonNativeDiscLimit i (fun n ↦ (s n).val) upper h, hi, ho,
    h₀, h₁, (target_components i upper).2⟩

private theorem finitePhase_collar (i : Fin 3) (s : ℕ → TopPhaseFibre i)
    (h : Tendsto (fun n ↦ (s n).val) atTop (𝓝 (axisA i))) :
    ∀ᶠ n in atTop, ((s n).val - axisA i) ^ 2 ≤ 1 := by
  have hc : Continuous (fun r : ℝ ↦ (r - axisA i) ^ 2) := (continuous_id.sub continuous_const).pow 2
  have hh := hc.continuousAt.tendsto.comp h
  have hz : (axisA i - axisA i) ^ 2 < (1 : ℝ) := by norm_num
  exact (hh.eventually (gt_mem_nhds hz)).mono fun _ h ↦ h.le

/-- The entire physical observation agrees with the old top configuration
on an open collar of the finite break, after accounting for the raw mark order. -/
theorem topCommonObservation_finite_collar (i : Fin 3) (s : TopPhaseFibre i)
    (h : (s.val - axisA i) ^ 2 ≤ 1) :
    topCommonObservation i s = topObservation i s := by
  have hbase := topCommonMarkedDisc_near_break i s.val h
  have hc := topCommonPhaseCut_near_break i s.val h
  have hm : (topCommonMarkedDisc i s.val).map.val.closedMap = (topMarkedRepresentative i s.val).map.val.closedMap := by
    rw [hbase]
    apply ContinuousMap.ext
    intro q
    exact normalizedDisc_eqOn_based i p₃ q.property
  have ho : (topCommonMarkedDisc i s.val).mark 1 = (topMarkedRepresentative i s.val).mark 0 := by
    rw [hbase]
    rfl
  have hi : (topCommonMarkedDisc i s.val).mark 0 = (topMarkedRepresentative i s.val).mark 1 := by
    rw [hbase]
    rfl
  have hr : topCommonRayMap I⁻ (topCommonPhaseCut i s.val, (upperOrbit i s.val).eval 0) =
      adaptiveRay I⁻ ((upperOrbit i s.val).eval 0) := by
    rw [hc, topCommonRayMap_no_rotation]
  have hq : topCommonRayMap I⁺ (topCommonPhaseCut i s.val, p₃) = adaptiveRay I⁺ ((upperOrbit i s.val).eval 1) := by
    rw [hc, topCommonRayMap_no_rotation, upperOrbit_exterior]
  exact Prod.ext hm (Prod.ext ho (Prod.ext hi (Prod.ext hr hq)))

/-- The complete transported output curve evaluated at shifted time.
On the finite collar this is exactly ordinary flow translation. -/
def topCommonShiftedOutput (i : Fin 3) (s : TopPhaseFibre i) (t : ℝ) :
    C((univ : Set ℝ), TrineLevel) :=
  (topCommonRayMap univ (topCommonPhaseCut i s.val, (upperOrbit i s.val).eval 0)).comp
    ⟨fun u ↦ ⟨t + u.val, mem_univ _⟩, (continuous_const.add continuous_subtype_val).subtype_mk _⟩

private theorem topCommonShiftedOutput_finite_collar (i : Fin 3) (s : TopPhaseFibre i) (t : ℝ)
    (h : (s.val - axisA i) ^ 2 ≤ 1) :
    topCommonShiftedOutput i s t = adaptiveRay univ (Φ t ((upperOrbit i s.val).eval 0)) := by
  unfold topCommonShiftedOutput
  rw [topCommonPhaseCut_near_break i s.val h, topCommonRayMap_no_rotation]
  apply ContinuousMap.ext
  intro u
  change Φ (t + u.val) ((upperOrbit i s.val).eval 0) =
    Φ u.val (Φ t ((upperOrbit i s.val).eval 0))
  rw [add_comm, Flow.map_add]

/-- The two finite cut sectors have the original actual compact-open
Morse limits, including the specified translated complete tail. -/
theorem topCommonNativeFiniteBreak (i : Fin 3) (s : ℕ → TopPhaseFibre i) (upper : Bool)
    (hside : ∀ᶠ n in atTop, if upper then axisA i < (s n).val else (s n).val < axisA i)
    (h : Tendsto (fun n ↦ (s n).val) atTop (𝓝 (axisA i))) :
    (∀ᶠ n in atTop, topCommonObservation i (s n) = topObservation i (s n)) ∧
    ∃ (σ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono σ ∧ Tendsto τ atTop atBot ∧
      Tendsto (fun n ↦ (topCommonObservation i (s (σ n))).2.2.2.1)
        atTop (𝓝 (adaptiveRay I⁻ ((upperOrbit i (axisA i)).eval 0))) ∧
      Tendsto (fun n ↦ topCommonShiftedOutput i (s (σ n)) (τ n))
        atTop (𝓝 (adaptiveRay univ (topFiniteSectorTail i upper).val)) := by
  have hclose := finitePhase_collar i s h
  have hobs := hclose.mono (fun n hn ↦ topCommonObservation_finite_collar i (s n) hn)
  obtain ⟨σ, τ, hσ, hτ, hu, hv⟩ := topFiniteBreak_sector_subseq i s upper hside h
  refine ⟨hobs, σ, τ, hσ, hτ, hu.congr' ?_, hv.congr' ?_⟩
  · exact (hσ.tendsto_atTop.eventually hobs).mono
      (fun _ hn ↦ (congrArg (fun a : TopNativeObservation ↦ a.2.2.2.1) hn).symm)
  · exact (hσ.tendsto_atTop.eventually hclose).mono
      (fun n hn ↦ (topCommonShiftedOutput_finite_collar i (s (σ n)) (τ n) hn).symm)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

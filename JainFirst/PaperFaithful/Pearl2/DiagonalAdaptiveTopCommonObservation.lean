module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonConfiguration
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayFamilySmooth
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopObservation
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayField
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayFamilySmooth
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopObservation
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopFiniteBreak
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-! The actual transported observations give the native interior topology and the cut-ray limits. -/

public noncomputable section

open Complex Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMorseBoundary HighUnary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow

/-- The model ray is jointly continuous in the rotation parameter and its original marked point. -/
def topCommonRayMap (s : Set ℝ) : C(ℝ × TrineLevel, C(s, TrineLevel)) := by
  let f (p : ℝ × (ℝ × TrineLevel)) := topCommonRayFamily p.2.1 p.1 p.2.2
  let g (w : (ℝ × TrineLevel) × s) := (w.2.val, w.1)
  have hf : Continuous f := family_joint_forward.continuous
  have hg : Continuous g :=
    (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
  exact (⟨f ∘ g, hf.comp hg⟩ : C((ℝ × TrineLevel) × s, TrineLevel)).curry

theorem topCommonRayMap_apply (s : Set ℝ) (a : ℝ) (p : TrineLevel) (t : s) :
    topCommonRayMap s (a, p) t = topCommonPhysicalRay a p t.val := by
  unfold topCommonRayMap
  rfl

theorem topCommonRayMap_no_rotation (s : Set ℝ) (p : TrineLevel) :
    topCommonRayMap s (0, p) = adaptiveRay s p := by
  apply ContinuousMap.ext
  intro t
  rw [topCommonRayMap_apply, topCommonPhysicalRay, zero_mul, topCommonTrineEquiv_left le_rfl,
    Equiv.refl_apply]
  rfl

theorem topCommonNativeRayLimits (i : Fin 3) (s : ℕ → ℝ) (upper : Bool)
    (h : Tendsto s atTop (if upper then atTop else atBot)) :
    Tendsto (fun n ↦ topCommonRayMap (Ici (0 : ℝ)) (topCommonPhaseCut i (s n), p₃)) atTop
      (𝓝 (topCommonRayMap (Ici 0) (1, p₃))) ∧
    Tendsto (fun n ↦ topCommonRayMap (Iic (0 : ℝ))
      (topCommonPhaseCut i (s n), (upperOrbit i (s n)).eval 0)) atTop
      (𝓝 (topCommonRayMap (Iic 0) (1, p₃))) := by
  have hc : Tendsto (fun n ↦ topCommonPhaseCut i (s n)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr'
      ((h.eventually (topCommonPhaseCut_tendsto_plateau i upper)).mono (fun _ h ↦ h.symm))
  have ho : Tendsto (fun n ↦ (upperOrbit i (s n)).eval 0) atTop (𝓝 p₃) := by
    cases upper
    · exact (upperOrbit_output_tendsto_top_collision i).1.comp h
    · exact (upperOrbit_output_tendsto_top_collision i).2.comp h
  exact ⟨(topCommonRayMap (Ici 0)).continuous.continuousAt.tendsto.comp (hc.prodMk_nhds tendsto_const_nhds),
    (topCommonRayMap (Iic 0)).continuous.continuousAt.tendsto.comp (hc.prodMk_nhds ho)⟩

/-- The observed native topology records the entire closed map and both rays. -/
def topCommonObservation (i : Fin 3) (s : TopPhaseFibre i) : TopNativeObservation :=
  let u := topCommonMarkedDisc i s.val
  let a := topCommonPhaseCut i s.val
  ⟨u.map.val.closedMap, u.mark 1, u.mark 0,
    topCommonRayMap (Iic 0) (a, (upperOrbit i s.val).eval 0), topCommonRayMap (Ici 0) (a, p₃)⟩

private theorem output_mark_value (i : Fin 3) (s : ℝ) :
    ((topCommonMarkedDisc i s).mark 1 : ℂ) = (sourcePhase s : ℂ) := by
  rw [topCommonMarkedDisc, triangleTwoMarkedDisc, secondMarkEmbedding]
  rfl

private theorem common_observation_source (i : Fin 3) (s : TopPhaseFibre i) :
    AdaptiveUnary.sourceCoordinate (topCommonObservation i s) = s.val := by
  change ((topCommonMarkedDisc i s.val).mark 1 : ℂ).im /
    (1 - ((topCommonMarkedDisc i s.val).mark 1 : ℂ).re) = s.val
  rw [output_mark_value]
  exact phase_parameter_recover s.val

private theorem common_observation_continuous (i : Fin 3) : Continuous (topCommonObservation i) := by
  let maps := (⟨_, topCommonMarkedDisc_closed_continuous i⟩ : C(ℝ × closedDisc, TrineProduct)).curry
  have hm : Continuous (fun s : TopPhaseFibre i ↦ (topCommonMarkedDisc i s.val).map.val.closedMap) :=
    (maps.continuous.comp continuous_subtype_val).congr (fun _ ↦ rfl)
  have o : Continuous (fun s : TopPhaseFibre i ↦ (topCommonMarkedDisc i s.val).mark 1) := by
    apply continuous_induced_rng.2
    exact (continuous_subtype_val.comp (continuous_topSourcePhase.comp continuous_subtype_val)).congr
      (fun s ↦ (output_mark_value i s.val).symm)
  have r : Continuous (fun s : TopPhaseFibre i ↦ (topCommonMarkedDisc i s.val).mark 0) :=
    continuous_const (y := triangleFirstMark)
  have hc : Continuous (fun s : TopPhaseFibre i ↦ topCommonPhaseCut i s.val) :=
    (topCommonPhaseCut_smooth i).continuous.comp continuous_subtype_val
  have ho := (topCommonRayMap (Iic 0)).continuous.comp
    (hc.prodMk ((continuous_upperOrbit_output i).comp continuous_subtype_val))
  have hi := (topCommonRayMap (Ici 0)).continuous.comp
    (hc.prodMk (continuous_const (y := p₃)))
  exact hm.prodMk (o.prodMk (r.prodMk (ho.prodMk hi)))

private theorem common_source_continuous_on_range (i : Fin 3) :
    Continuous (fun a : range (topCommonObservation i) ↦ AdaptiveUnary.sourceCoordinate a.val) := by
  let q (a : range (topCommonObservation i)) : ℂ := a.val.2.1
  have hc : Continuous q := continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp
    (continuous_subtype_val : Continuous (Subtype.val : range (topCommonObservation i) → TopNativeObservation))))
  have hne (a : range (topCommonObservation i)) : 1 - (q a).re ≠ 0 := by
    obtain ⟨s, hs⟩ := a.property
    change 1 - ((a.val.2.1 : ℂ).re) ≠ 0
    rw [← hs]
    change 1 - ((topCommonMarkedDisc i s.val).mark 1 : ℂ).re ≠ 0
    rw [output_mark_value]
    change 1 - (s.val ^ 2 - 1) / (s.val ^ 2 + 1) ≠ 0
    intro he
    have hd : (s.val ^ 2 - 1) / (s.val ^ 2 + 1) = 1 := by linarith only [he]
    have hh := (div_eq_iff (phaseDen_pos s.val).ne').1 hd
    linarith only [hh]
  exact (Complex.continuous_im.comp hc).div (continuous_const.sub (Complex.continuous_re.comp hc)) hne

/-- The inverse recovers the real stabilized-domain parameter from the
literal moving source mark. This is an equivalence of native topologies. -/
def topCommonObservationHomeomorph (i : Fin 3) : TopPhaseFibre i ≃ₜ range (topCommonObservation i) := by
  have hi : Injective (topCommonObservation i) := by
    intro s t h
    apply Subtype.ext
    have he := congrArg AdaptiveUnary.sourceCoordinate h
    rwa [common_observation_source, common_observation_source] at he
  let e := Equiv.ofInjective (topCommonObservation i) hi
  refine ⟨e, (common_observation_continuous i).subtype_mk _, ?_⟩
  apply continuous_induced_rng.2
  refine (common_source_continuous_on_range i).congr fun a ↦ ?_
  have ha : topCommonObservation i (e.symm a) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  exact (congrArg AdaptiveUnary.sourceCoordinate ha).symm.trans (common_observation_source i (e.symm a))

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessAssembly
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessReadbackIntegration
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessWeightedTails
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessExteriorCentreJets
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessEndRates
import all JainFirst.Pairwise.NativeOrdinarySliceClosenessAssembly
import all JainFirst.Pairwise.NativeOrdinarySliceClosenessReadbackIntegration

/-! Literal end-to-end weighted readback from the two exact exterior
inverses and a uniform central inverse with the actual traces. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage
open Unconditional.SelectedWeight Unconditional.SelectedEndJets
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource NativeOrdinaryPhysicalPhaseSlices OrdinaryStagePreglue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "time" j => (ite (j = true) (1 : ℝ) 0)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
  {i m o : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) m o} {v : Strip (P.data s) i m}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "ι" => sphereProductInclusion (Dart E)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "D" => P.data s
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)
set_option quotPrecheck false in
local notation "Tube" R:max => (B R).coefficientSection.tube
local notation "ΩL" => (Prod.fst ⁻¹' Iio (-1 : ℝ) : Set Point)
local notation "ΩR" => (Prod.fst ⁻¹' Ioi (1 : ℝ) : Set Point)
set_option quotPrecheck false in
local notation "ΩM" => ({z : Point | |z.1| ≤ 2} : Set Point)

/-- The literal central component at width two, including its boundary
readout but requiring no central bound on weighted derivatives. -/
def RetainedOrdinaryCentralReadback : Prop :=
  ∀ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ L : ℝ,
    ∀ R : NeckRay W, L ≤ R.val → ∀ w : Strip D i o,
      (∀ z ∈ Floer.closedStrip ∩ ΩM,
        dist (stripMap w.map z) (stripMap (B R).map z) < η) →
      ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ (Floer.closedStrip ∩ ΩM) ∧
        (∀ z ∈ Floer.closedStrip ∩ ΩM,
          ‖ξ z‖ < min r W.radius ∧ (Tube R).tube (z,ξ z) = stripMap w.map z) ∧
        ∀ j a, (a,time j) ∈ ΩM → ξ (a,time j) ∈ literalPlanes W R j a

/-- At the unchanged ordinary weight, true end jets and the central
inverse suffice. The original exterior inverse and its quantitative
first-jet comparison are not hypotheses of this theorem. -/
theorem uniform_readback_of_central_and_retained_ends
    (hMid : RetainedOrdinaryCentralReadback W)
    {γ : ℝ} (hγ : δ < γ)
    (hW : AmbientEndJets G D s i o γ)
    (hUL : AmbientEndJets G D s m o γ) (hVR : AmbientEndJets G D s i m γ) :
    RetainedOrdinaryUniformReadback W := by
  intro ε hε
  let r := min ε (W.radius/2)
  have hr : 0 < r := lt_min hε (half_pos W.radius_pos)
  obtain ⟨ηL,hηL,hL⟩ := exists_retained_left_exterior_weighted_readback W hr
  obtain ⟨ηR,hηR,hR⟩ := exists_retained_right_exterior_weighted_readback W hr
  obtain ⟨ηM,hηM,T,hM⟩ := hMid r hr
  let η := min ηM (min ηL ηR)
  have hη : 0 < η := lt_min hηM (lt_min hηL hηR)
  refine ⟨η,hη,T,fun R hT w hClose ↦ ?_⟩
  have H := (B R).construction.physical G φ P
  have hDist (z : Point) :
      dist (stripMap w.map z) (stripMap (B R).map z) < η :=
    hClose (stripParameter z.1,chordParameter z.2)
  have lOpen : IsOpen ΩL := isOpen_Iio.preimage continuous_fst
  have rOpen : IsOpen ΩR := isOpen_Ioi.preimage continuous_fst
  obtain ⟨l,hl,lFit,lTrace,KL,hKL,lJet⟩ :=
    hL R w ΩL lOpen (fun z hz ↦ (show z.1 < -1 from hz).le) (by
      intro z hz
      rw [← H.2.2.2.2.2.1 z hz.1 (show z.1 < -1 from hz.2).le]
      exact (hDist z).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨q,hq,qFit,qTrace,KR,hKR,qJet⟩ :=
    hR R w ΩR rOpen (fun z hz ↦ (show 1 < z.1 from hz).le) (by
      intro z hz
      have hh := H.2.2.2.2.2.2.1 z hz.1 (show 1 < z.1 from hz.2).le
      rw [← show stripMap (B R).map z = stripMap v.map (z+(-R.val,0)) by
        simpa only [sub_eq_add_neg,Prod.neg_mk,neg_zero] using hh]
      exact (hDist z).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨c,hc,cFit,cTrace⟩ := hM R hT w (fun z _ ↦ (hDist z).trans_le (min_le_left _ _))
  let e (z : Point) := ι (stripMap w.map z) - ι (stripMap (B R).map z)
  let eL (z : Point) := ι (stripMap w.map z) - ι (stripMap u.map (z+(R.val,0)))
  let eR (z : Point) := ι (stripMap w.map z) - ι (stripMap v.map (z+(-R.val,0)))
  have he := (B R).memLp_actual_difference_of_spliced_end_jets hγ hW hUL hVR w
  have el (z : Point) (hz : z ∈ Floer.closedStrip ∩ ΩL) :
      stripJet δ eL z = stripJet δ e z :=
    (restored_left_difference_stripJet (B R) w lOpen
      (fun z hx ↦ (show z.1 < -1 from hx).le) δ hz).symm
  have er (z : Point) (hz : z ∈ Floer.closedStrip ∩ ΩR) :
      stripJet δ eR z = stripJet δ e z :=
    (restored_right_difference_stripJet (B R) w rOpen
      (fun z hx ↦ (show 1 < z.1 from hx).le) δ hz).symm
  let K := max KL KR
  have hK : 0 ≤ K := hKL.le.trans (le_max_left _ _)
  have hRad : r < (Tube R).radius :=
    ((min_le_right _ _).trans_lt (half_lt_self W.radius_pos)).trans_le
      (W.restored_framed R.val R.property).2.1
  have hPt {ξ : Point → Fibre} {Ω : Set Point}
      (hv : ∀ z ∈ Floer.closedStrip ∩ Ω, ‖ξ z‖ < min r W.radius)
      (ht : ∀ j a, (a,time j) ∈ Ω → ξ (a,time j) ∈ literalPlanes W R j a)
      (z : Point) (hz : z ∈ Floer.closedStrip ∩ Ω) :
      (B R).recoveredCoordinatePoint r z (ξ z) := by
    refine ⟨(hv z hz).le.trans (min_le_left _ _),?_,?_⟩
    · intro hz0
      have hPair : (z.1,time false) = z := Prod.ext rfl (by simpa using hz0.symm)
      have h := ht false z.1 (show (z.1,time false) ∈ Ω by rw [hPair]; exact hz.2)
      rw [hPair,literalPlanes_eq_coefficientPlanes W R] at h
      exact h
    · intro hz1
      have hPair : (z.1,time true) = z := Prod.ext rfl (by simpa using hz1.symm)
      have h := ht true z.1 (show (z.1,time true) ∈ Ω by rw [hPair]; exact hz.2)
      rw [hPair,literalPlanes_eq_coefficientPlanes W R] at h
      exact h
  obtain ⟨x,hx,_,hxM,hxZ,hxV⟩ := (B R).exists_actual_weighted_zero_of_three_readers
    w hw.1 he hK hr.le hRad l c q hl hc hq
    (fun z hz hs ↦ by
      have h := lJet δ z ⟨hz,hs⟩
      change ‖stripJet δ l z‖ ≤ KL * ‖stripJet δ eL z‖ at h
      rw [el z ⟨hz,hs⟩] at h
      exact ⟨(lFit z ⟨hz,hs⟩).2,
        hPt (fun y hy ↦ (lFit y hy).1) lTrace z ⟨hz,hs⟩,
        h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩)
    (fun z hz hs ↦ ⟨(cFit z ⟨hz,hs⟩).2,
      hPt (fun y hy ↦ (cFit y hy).1) cTrace z ⟨hz,hs⟩⟩)
    (fun z hz hs ↦ by
      have h := qJet δ z ⟨hz,hs⟩
      change ‖stripJet δ q z‖ ≤ KR * ‖stripJet δ eR z‖ at h
      rw [er z ⟨hz,hs⟩] at h
      exact ⟨(qFit z ⟨hz,hs⟩).2,
        hPt (fun y hy ↦ (qFit y hy).1) qTrace z ⟨hz,hs⟩,
        h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩)
  exact ⟨x,hx,hxM,hxV.trans (min_le_left _ _),hxZ⟩

open NativeBaseStage in
/-- The selected ordinary reader uses the same accepted local packet
at the unchanged retained weight, including for the empty-stage ends. -/
theorem uniform_readback_of_central_on_original_packet
    (hMid : RetainedOrdinaryCentralReadback W) {rate : ℝ}
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL) :
    RetainedOrdinaryUniformReadback W := by
  obtain ⟨γ,hγ,hW,hL,hR⟩ :=
    exists_same_packet_ordinary_three_end_rates hw hPacket i m o
  exact uniform_readback_of_central_and_retained_ends W hMid hγ hW hL hR

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.uniform_readback_of_central_and_retained_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.uniform_readback_of_central_and_retained_ends

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.uniform_readback_of_central_on_original_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.uniform_readback_of_central_on_original_packet

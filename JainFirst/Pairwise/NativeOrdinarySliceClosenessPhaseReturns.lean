module

public import JainFirst.Pairwise.NativeOrdinaryPhasePosition

/-! Continuous return to the original ordinary-stage physical phases. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhasePosition

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open Unconditional.StageRegularity TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Point" => (ℝ × ℝ)

section Component

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : mixedStageChord G A stage} (u : Strip A input output)
  (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes))
  {δ : ℝ}

local notation "P" => (Dart E → UnitSphere)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (Dart E → Vec3)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "IP" => 𝓘(ℝ,Point)
local notation "IE" => 𝓘(ℝ,Fibre)
local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP IE)
  (ModelWithCorners.prod IP Iₛ) (Point × Fibre) (Point × P) ∞
local notation "ι" => sphereProductInclusion (Dart E)
local notation "m₀" => MixedStageCompatibleCoreMap.ofStrip G u
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem exists_original_test_continuous_return
    (hδ : 0 ≤ δ) (K : InteriorPhaseTest Fibre) (chart : PhaseChart)
    (e : Fibre ≃ₗᵢ[ℝ] Fibre) {r : ℝ} (hr : 0 < r)
    (hSource : ∀ w ∈ tsupport K.cutoff, ∀ x ∈ ball (0 : Fibre) r,
      (w,x) ∈ chart.source)
    (hGraph : ∀ w ∈ tsupport K.cutoff, ∀ x ∈ ball (0 : Fibre) r,
      chart (w,x) = (w,mixedStageCompatibleCoreSpatialCompactTube G φ axes m₀ T
        ((stripParameter w.1,chordParameter w.2),e x)))
    (hNorm : (∫ w, K.cutoff w * K.covector (e.symm
      (mixedStageCompatibleCoreTranslationField G φ axes u T w))) = 1) :
    ∃ U : Set C(Point, P), IsOpen U ∧ shiftedPhysicalMap 0 u.map ∈ U ∧
      ∃ s : C(Point, P) → ℝ, ContinuousOn s U ∧ s (shiftedPhysicalMap 0 u.map) = 0 ∧
        ∀ m ∈ U, physicalShift (s m) m ∈ physicalPhaseDomain K chart 0 ∧ physicalPhase K chart 0 (ContinuousLinearEquiv.refl ℝ Fibre) (physicalShift (s m) m) = 0 := by
  obtain ⟨H,V,hV,hmV,hAgree,hF₀,hD₀,hFC,hDC⟩ := exists_original_test_kernel G φ axes u T hδ K chart e hr hSource hGraph hNorm
  let F (a : ℝ) (m : C(Point, P)) := stripShiftIntegral H (1, 0) (ι ∘ m) a
  let centreMap := shiftedPhysicalMap 0 u.map
  obtain ⟨_,_,U₀,hU₀,hmU₀,root,hCont,hZero,hRoot⟩ :=
    exists_continuous_unique_small_shift F hFC hDC hF₀ (by rw [hD₀.deriv]; norm_num)
  let s (m : C(Point, P)) := -root m
  have hs : ContinuousOn s U₀ := hCont.neg
  have hsz : s centreMap = 0 := (congrArg (fun x : ℝ ↦ -x) hZero).trans neg_zero
  have hAct : ContinuousAt (fun m ↦ physicalShift (s m) m) centreMap :=
    continuous_physicalShift.continuousAt.comp
      ((hs.continuousAt (hU₀.mem_nhds hmU₀)).prodMk continuousAt_id)
  have hmThat : physicalShift (s centreMap) centreMap ∈ V := by simpa [hsz] using hmV
  have hPre : {m | physicalShift (s m) m ∈ V} ∈ 𝓝 centreMap := hAct (hV.mem_nhds hmThat)
  obtain ⟨U,hSub,hU,hmU⟩ := mem_nhds_iff.1 (inter_mem (hU₀.mem_nhds hmU₀) hPre)
  refine ⟨U,hU,hmU,s,hs.mono (hSub.trans inter_subset_left),hsz,?_⟩
  intro m hm
  obtain ⟨hm0,hm1⟩ := hSub hm
  obtain ⟨hDom,hPhase⟩ := hAgree _ hm1
  refine ⟨hDom,hPhase.trans ?_⟩
  have hI : stripShiftIntegral H (1, 0) (ι ∘ physicalShift (s m) m) 0 = F (root m) m := by
    simp only [stripShiftIntegral, zero_smul, add_zero, Function.comp_apply, physicalShift_apply, F]
    apply integral_congr_ae
    filter_upwards with z
    have he : z - (s m, 0) = z + root m • ((1, 0) : Point) := by
      ext <;> simp [s,sub_eq_add_neg]
    exact congrArg (fun w : Point ↦ H (z, ι (m w))) he
  exact hI.trans (hRoot m hm0).2.1

end Component
end JainFirst.Pairwise.NativeOrdinaryPhasePosition

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource TrineAmbient.PhysicalPhaseSlices
open NativeOrdinaryPhasePosition

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  {W : RetainedFrames G φ hw u v}

local notation "Pt" => Dart E → UnitSphere

namespace OriginalPairPhysicalPhaseSlices
variable (C : OriginalPairPhysicalPhaseSlices W)

/-- Return continuously to the original left phase, including at the base stage. -/
theorem exists_left_continuous_physical_return :
    ∃ U : Set C(Point,Pt), IsOpen U ∧ shiftedPhysicalMap 0 u.map ∈ U ∧
      ∃ s : C(Point,Pt) → ℝ, ContinuousOn s U ∧ s (shiftedPhysicalMap 0 u.map) = 0 ∧
        ∀ m ∈ U, physicalShift (s m) m ∈ C.left_domain ∧
          C.left_phase (physicalShift (s m) m) = 0 := by
  let R : Ici C.neck := ⟨C.neck,mem_Ici.mpr le_rfl⟩
  apply exists_original_test_continuous_return G φ W.axes u W.left hw.1.le
    C.left C.left_chart (leftComponentCoordinate W)
    (originalTubeOnRay W C.start_le R).radius_pos
  · intro w hw x hx
    rw [C.left_source]
    exact ⟨C.left_support hw,⟨R,hx⟩⟩
  · intro w _ x _
    rw [C.left_graph]
    exact congrArg (fun y : Pt ↦ (w,y)) (leftTube_component W w x)
  · exact C.left_normalized

/-- Return continuously to the original right phase, including at the base stage. -/
theorem exists_right_continuous_physical_return :
    ∃ U : Set C(Point,Pt), IsOpen U ∧ shiftedPhysicalMap 0 v.map ∈ U ∧
      ∃ s : C(Point,Pt) → ℝ, ContinuousOn s U ∧ s (shiftedPhysicalMap 0 v.map) = 0 ∧
        ∀ m ∈ U, physicalShift (s m) m ∈ C.right_domain ∧
          C.right_phase (physicalShift (s m) m) = 0 := by
  let R : Ici C.neck := ⟨C.neck,mem_Ici.mpr le_rfl⟩
  apply exists_original_test_continuous_return G φ W.axes v W.right hw.1.le
    C.right C.right_chart (rightComponentCoordinate W)
    (originalTubeOnRay W C.start_le R).radius_pos
  · intro w hw x hx
    rw [C.right_source]
    exact ⟨C.right_support hw,⟨R,hx⟩⟩
  · intro w _ x _
    rw [C.right_graph]
    exact congrArg (fun y : Pt ↦ (w,y)) (rightTube_component W w x)
  · exact C.right_normalized

end OriginalPairPhysicalPhaseSlices
end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhasePosition.exists_original_test_continuous_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhasePosition.exists_original_test_continuous_return

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices.exists_left_continuous_physical_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices.exists_left_continuous_physical_return

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices.exists_right_continuous_physical_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices.exists_right_continuous_physical_return

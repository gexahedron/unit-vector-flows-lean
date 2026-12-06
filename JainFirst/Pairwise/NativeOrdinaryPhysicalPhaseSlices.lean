module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesComponentTests
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesPhysical
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesPhaseMap
public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationReadout
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-! Physical two-phase slices on the exact retained ordinary-stage charts.
The physical inverse is fixed on the union of the original admitted
radii, so the entire coordinate region is retained at every neck. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ,Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => Dart E → Plane
local notation "Pt" => Dart E → UnitSphere
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "IE" => 𝓘(ℝ,Fibre)
local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP IE)
  (ModelWithCorners.prod IP Iₛ) (Point × Fibre) (Point × Pt) ∞
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)

/-- The selected physical data, before any use of an individual neck. -/
structure OriginalPairPhysicalPhaseSlices where
  width : ℝ
  width_pos : 0 < width
  neck : ℝ
  start_le : W.frames.start ≤ neck
  width_neck : width+1 ≤ neck
  left : InteriorPhaseTest Fibre
  right : InteriorPhaseTest Fibre
  left_support : tsupport left.cutoff ⊆ componentPhaseWindow width
  right_support : tsupport right.cutoff ⊆ componentPhaseWindow width
  left_normalized : (∫ w,left.cutoff w * left.covector (leftPhysicalTranslation W w)) = 1
  right_normalized : (∫ w,right.cutoff w * right.covector (rightPhysicalTranslation W w)) = 1
  left_chart : PhaseChart
  right_chart : PhaseChart
  left_source : left_chart.source = componentPhaseWindow width ×ˢ originalRadiusUnion W start_le
  right_source : right_chart.source = componentPhaseWindow width ×ˢ originalRadiusUnion W start_le
  left_graph : (left_chart : Point × Fibre → Point × Pt) = fun p ↦ (p.1,leftTube W p)
  right_graph : (right_chart : Point × Fibre → Point × Pt) = fun p ↦ (p.1,rightTube W p)

namespace OriginalPairPhysicalPhaseSlices

variable {W} (C : OriginalPairPhysicalPhaseSlices W)

def left_domain : Set C(Point,Pt) := physicalPhaseDomain C.left C.left_chart 0

def right_domain : Set C(Point,Pt) := physicalPhaseDomain C.right C.right_chart 0

def left_phase : C(Point,Pt) → ℝ :=
  physicalPhase C.left C.left_chart 0 (ContinuousLinearEquiv.refl ℝ Fibre)

def right_phase : C(Point,Pt) → ℝ :=
  physicalPhase C.right C.right_chart 0 (ContinuousLinearEquiv.refl ℝ Fibre)

theorem left_domain_open : IsOpen C.left_domain := isOpen_physicalPhaseDomain _ _ _
theorem right_domain_open : IsOpen C.right_domain := isOpen_physicalPhaseDomain _ _ _
theorem left_phase_continuous : ContinuousOn C.left_phase C.left_domain :=
  continuousOn_physicalPhase _ _ _ _
theorem right_phase_continuous : ContinuousOn C.right_phase C.right_domain :=
  continuousOn_physicalPhase _ _ _ _

/-- The native compactified-map topology is the actual phase domain
seen by the paper. These are restrictions of the same physical phases. -/
theorem left_nativeDomain_open (a : ℝ) :
    IsOpen ((shiftedPhysicalMap a : C(ChordInterval × ChordInterval,Pt) → C(Point,Pt)) ⁻¹'
      C.left_domain) :=
  C.left_domain_open.preimage (continuous_shiftedPhysicalMap a)

theorem right_nativeDomain_open (a : ℝ) :
    IsOpen ((shiftedPhysicalMap a : C(ChordInterval × ChordInterval,Pt) → C(Point,Pt)) ⁻¹'
      C.right_domain) :=
  C.right_domain_open.preimage (continuous_shiftedPhysicalMap a)

theorem left_nativePhase_continuous (a : ℝ) :
    ContinuousOn (fun m : C(ChordInterval × ChordInterval,Pt) ↦ C.left_phase (shiftedPhysicalMap a m))
      (shiftedPhysicalMap a ⁻¹' C.left_domain) :=
  C.left_phase_continuous.comp (continuous_shiftedPhysicalMap a).continuousOn (fun _ hm ↦ hm)

theorem right_nativePhase_continuous (a : ℝ) :
    ContinuousOn (fun m : C(ChordInterval × ChordInterval,Pt) ↦ C.right_phase (shiftedPhysicalMap a m))
      (shiftedPhysicalMap a ⁻¹' C.right_domain) :=
  C.right_phase_continuous.comp (continuous_shiftedPhysicalMap a).continuousOn (fun _ hm ↦ hm)

private theorem originalRadiusZero : (0 : Fibre) ∈ originalRadiusUnion W C.start_le := by
  let R : Ici C.neck := ⟨C.neck,mem_Ici.mpr le_rfl⟩
  exact ⟨R,mem_ball_self (originalTubeOnRay W C.start_le R).radius_pos⟩

private theorem left_chart_at_zero (w : Point) :
    C.left_chart (w,(0 : Fibre)) = (w,shiftedPhysicalMap 0 u.map w) := by
  rw [C.left_graph]
  change (w,leftTube W (w,0)) = (w,stripMap u.map (w-(0,0)))
  rw [leftTube_zero,show w-(0,0)=w from sub_zero w]

private theorem right_chart_at_zero (w : Point) :
    C.right_chart (w,(0 : Fibre)) = (w,shiftedPhysicalMap 0 v.map w) := by
  rw [C.right_graph]
  change (w,rightTube W (w,0)) = (w,stripMap v.map (w-(0,0)))
  rw [rightTube_zero,show w-(0,0)=w from sub_zero w]

/-- The domain of each fixed physical phase contains its original strip. -/
theorem left_centre_in_domain : shiftedPhysicalMap 0 u.map ∈ C.left_domain := by
  intro w hw
  change (w-(0,0),shiftedPhysicalMap 0 u.map w) ∈ C.left_chart.target
  rw [show w-(0,0)=w from sub_zero w]
  have hsrc : (w,(0 : Fibre)) ∈ C.left_chart.source := by
    rw [C.left_source]
    exact ⟨C.left_support hw,C.originalRadiusZero⟩
  exact C.left_chart_at_zero w ▸ C.left_chart.map_source hsrc

theorem right_centre_in_domain : shiftedPhysicalMap 0 v.map ∈ C.right_domain := by
  intro w hw
  change (w-(0,0),shiftedPhysicalMap 0 v.map w) ∈ C.right_chart.target
  rw [show w-(0,0)=w from sub_zero w]
  have hsrc : (w,(0 : Fibre)) ∈ C.right_chart.source := by
    rw [C.right_source]
    exact ⟨C.right_support hw,C.originalRadiusZero⟩
  exact C.right_chart_at_zero w ▸ C.right_chart.map_source hsrc

/-- The physical inverse is the original component tubular inverse on
its complete admitted radial union, not only on a set of solutions. -/
theorem left_original_tubular_inverse
    (S : SpatialStripTube Iₛ (M := Pt) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ W.axes (MixedStageCompatibleCoreMap.ofStrip G u) W.left))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
      (MixedStageCompatibleCoreMap.ofStrip G u) W.left)
    (w : Point) (hw : w ∈ tsupport C.left.cutoff)
    (x : Fibre) (hx : x ∈ originalRadiusUnion W C.start_le) :
    (C.left_chart.symm (w,S.tube (w,leftComponentCoordinate W x))).2 = x := by
  have hsrc : (w,x) ∈ C.left_chart.source := by rw [C.left_source]; exact ⟨C.left_support hw,hx⟩
  have he : C.left_chart (w,x) = (w,S.tube (w,leftComponentCoordinate W x)) := by
    rw [C.left_graph]
    change (w,leftTube W (w,x)) = (w,S.tube (w,leftComponentCoordinate W x))
    rw [leftTube_component,← hTube,S.compactTube_pullback]
  exact congrArg Prod.snd ((congrArg (fun y ↦ C.left_chart.symm y) he).symm.trans
    (C.left_chart.left_inv hsrc))

theorem right_original_tubular_inverse
    (S : SpatialStripTube Iₛ (M := Pt) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ W.axes (MixedStageCompatibleCoreMap.ofStrip G v) W.right))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
      (MixedStageCompatibleCoreMap.ofStrip G v) W.right)
    (w : Point) (hw : w ∈ tsupport C.right.cutoff)
    (x : Fibre) (hx : x ∈ originalRadiusUnion W C.start_le) :
    (C.right_chart.symm (w,S.tube (w,rightComponentCoordinate W x))).2 = x := by
  have hsrc : (w,x) ∈ C.right_chart.source := by rw [C.right_source]; exact ⟨C.right_support hw,hx⟩
  have he : C.right_chart (w,x) = (w,S.tube (w,rightComponentCoordinate W x)) := by
    rw [C.right_graph]
    change (w,rightTube W (w,x)) = (w,S.tube (w,rightComponentCoordinate W x))
    rw [rightTube_component,← hTube,S.compactTube_pullback]
  exact congrArg Prod.snd ((congrArg (fun y ↦ C.right_chart.symm y) he).symm.trans
    (C.right_chart.left_inv hsrc))

/-- The physical phases are centered at the original two strips. -/
theorem left_phase_at_original_zero : C.left_phase (shiftedPhysicalMap 0 u.map) = 0 := by
  change (∫ w in tsupport C.left.cutoff, C.left.cutoff w * C.left.covector
    ((ContinuousLinearEquiv.refl ℝ Fibre) (C.left_chart.symm
      (w-(0,0),shiftedPhysicalMap 0 u.map w)).2) ∂(volume.restrict Floer.openStrip)) = 0
  calc
    _ = ∫ _w in tsupport C.left.cutoff, (0 : ℝ) ∂(volume.restrict Floer.openStrip) := by
      apply setIntegral_congr_fun (isClosed_tsupport C.left.cutoff).measurableSet
      intro w hw
      have hsrc : (w,(0 : Fibre)) ∈ C.left_chart.source := by
        rw [C.left_source]
        exact ⟨C.left_support hw,C.originalRadiusZero⟩
      have hi := C.left_chart.left_inv hsrc
      rw [C.left_chart_at_zero w] at hi
      change C.left.cutoff w * C.left.covector ((ContinuousLinearEquiv.refl ℝ Fibre)
        (C.left_chart.symm (w-(0,0),shiftedPhysicalMap 0 u.map w)).2) = 0
      rw [show w-(0,0)=w from sub_zero w]
      calc
        _ = C.left.cutoff w * C.left.covector ((ContinuousLinearEquiv.refl ℝ Fibre) (0 : Fibre)) :=
          congrArg (fun y : Point × Fibre ↦
            C.left.cutoff w * C.left.covector ((ContinuousLinearEquiv.refl ℝ Fibre) y.2)) hi
        _ = 0 := by simp
    _ = 0 := by simp

theorem right_phase_at_original_zero : C.right_phase (shiftedPhysicalMap 0 v.map) = 0 := by
  change (∫ w in tsupport C.right.cutoff, C.right.cutoff w * C.right.covector
    ((ContinuousLinearEquiv.refl ℝ Fibre) (C.right_chart.symm
      (w-(0,0),shiftedPhysicalMap 0 v.map w)).2) ∂(volume.restrict Floer.openStrip)) = 0
  calc
    _ = ∫ _w in tsupport C.right.cutoff, (0 : ℝ) ∂(volume.restrict Floer.openStrip) := by
      apply setIntegral_congr_fun (isClosed_tsupport C.right.cutoff).measurableSet
      intro w hw
      have hsrc : (w,(0 : Fibre)) ∈ C.right_chart.source := by
        rw [C.right_source]
        exact ⟨C.right_support hw,C.originalRadiusZero⟩
      have hi := C.right_chart.left_inv hsrc
      rw [C.right_chart_at_zero w] at hi
      change C.right.cutoff w * C.right.covector ((ContinuousLinearEquiv.refl ℝ Fibre)
        (C.right_chart.symm (w-(0,0),shiftedPhysicalMap 0 v.map w)).2) = 0
      rw [show w-(0,0)=w from sub_zero w]
      calc
        _ = C.right.cutoff w * C.right.covector ((ContinuousLinearEquiv.refl ℝ Fibre) (0 : Fibre)) :=
          congrArg (fun y : Point × Fibre ↦
            C.right.cutoff w * C.right.covector ((ContinuousLinearEquiv.refl ℝ Fibre) y.2)) hi
        _ = 0 := by simp
    _ = 0 := by simp

/-- The two original native-source covectors are defined by the same
fixed tests at all necks, whether or not below the geometric threshold. -/
def left_functional (R : NeckRay W) : StripW1p δ (literalPlanes W R) 4 →L[ℝ] ℝ :=
  literalPhaseFunctional C.left hw.1.le R.val (cornerTwist (T R))

def right_functional (R : NeckRay W) : StripW1p δ (literalPlanes W R) 4 →L[ℝ] ℝ :=
  literalPhaseFunctional C.right hw.1.le (-R.val) (cornerTwist (T R))

/-- The exact closed two-phase slice consumed by the ordinary derivative
inverse; no kernel of a different realization is substituted. -/
def slice (R : NeckRay W) : Submodule ℝ (StripW1p δ (literalPlanes W R) 4) :=
  (C.left_functional R).ker ⊓ (C.right_functional R).ker

/-- The state transport only exposes the planes of the very same chart;
its physical map is exactly the original native map at every state. -/
private theorem coefficientState_map (R : NeckRay W)
    (x : StripW1p δ (literalPlanes W R) 4) :
    (W.restored R.val R.property).coefficientSection.tube.map (literalCoefficientState W R x) =
      (W.restored R.val R.property).nativeChart.map x := by
  simp only [literalCoefficientState, stripPlanesCongr, literalPlanes,
    RestoredPreglue.nativeChart, CoefficientSection.chart]
  rfl

theorem left_pullback (R : NeckRay W) (hR : C.neck ≤ R.val)
    (x : StripW1p δ (literalPlanes W R) 4)
    (hx : x ∈ (W.restored R.val R.property).nativeChart.region) :
    shiftedPhysicalMap R.val ((W.restored R.val R.property).nativeChart.map x) ∈ C.left_domain ∧
      C.left_phase (shiftedPhysicalMap R.val ((W.restored R.val R.property).nativeChart.map x)) =
        C.left_functional R x := by
  have H := physicalPhase_pullback_of_twisted_plateau C.left C.left_chart 0
    (LinearIsometryEquiv.refl ℝ Fibre) (cornerTwist (T R)) hw.1.le
    (W.restored R.val R.property).coefficientSection.tube R.val (by
      intro w hw v hv
      have hwU := C.left_support hw
      have hz : w-(0,0)=w := sub_zero w
      refine ⟨?_,?_⟩
      · rw [hz,C.left_source]
        exact ⟨hwU,⟨⟨R.val,mem_Ici.mpr hR⟩,hv⟩⟩
      · rw [hz,C.left_graph]
        have hplateau : w.1-R.val ≤ -1 := by
          have hb := hwU.1.2
          have hn := C.width_neck.trans hR
          linarith
        exact congrArg (fun z : Pt ↦ (w,z))
          (restoredTube_left W R w (Ioo_subset_Icc_self hwU.2) hplateau v).symm)
    (literalCoefficientState W R x) ((literalCoefficientState_mem_region W R x).2 hx)
  rw [coefficientState_map R x] at H
  refine ⟨H.1,H.2.trans ?_⟩
  change C.left.ambientFunctional δ hw.1.le R.val
      (cornerTwist (T R)).symm.toContinuousLinearEquiv (literalCoefficientState W R x).val =
    C.left.ambientFunctional δ hw.1.le R.val (cornerTwist (T R)).symm.toContinuousLinearEquiv x.val
  rw [literalCoefficientState_val]

theorem right_pullback (R : NeckRay W) (hR : C.neck ≤ R.val)
    (x : StripW1p δ (literalPlanes W R) 4)
    (hx : x ∈ (W.restored R.val R.property).nativeChart.region) :
    shiftedPhysicalMap (-R.val) ((W.restored R.val R.property).nativeChart.map x) ∈ C.right_domain ∧
      C.right_phase (shiftedPhysicalMap (-R.val) ((W.restored R.val R.property).nativeChart.map x)) =
        C.right_functional R x := by
  have H := physicalPhase_pullback_of_twisted_plateau C.right C.right_chart 0
    (LinearIsometryEquiv.refl ℝ Fibre) (cornerTwist (T R)) hw.1.le
    (W.restored R.val R.property).coefficientSection.tube (-R.val) (by
      intro w hw v hv
      have hwU := C.right_support hw
      have hz : w-(0,0)=w := sub_zero w
      refine ⟨?_,?_⟩
      · rw [hz,C.right_source]
        exact ⟨hwU,⟨⟨R.val,mem_Ici.mpr hR⟩,hv⟩⟩
      · rw [hz,C.right_graph]
        have hplateau : 1 ≤ w.1+R.val := by
          have hb := hwU.1.1
          have hn := C.width_neck.trans hR
          linarith
        exact congrArg (fun z : Pt ↦ (w,z))
          (restoredTube_right W R w (Ioo_subset_Icc_self hwU.2) hplateau v).symm)
    (literalCoefficientState W R x) ((literalCoefficientState_mem_region W R x).2 hx)
  rw [coefficientState_map R x] at H
  refine ⟨H.1,H.2.trans ?_⟩
  change C.right.ambientFunctional δ hw.1.le (-R.val)
      (cornerTwist (T R)).symm.toContinuousLinearEquiv (literalCoefficientState W R x).val =
    C.right.ambientFunctional δ hw.1.le (-R.val) (cornerTwist (T R)).symm.toContinuousLinearEquiv x.val
  rw [literalCoefficientState_val]

theorem support_disjoint (R : NeckRay W) (hR : C.neck ≤ R.val) (z : Point) :
    C.left.cutoff (z+(R.val,0)) * C.right.cutoff (z+(-R.val,0)) = 0 := by
  by_contra hn
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hn
  have hL := C.left_support (subset_tsupport _ hl)
  have hR' := C.right_support (subset_tsupport _ hr)
  have hl' : z.1+R.val < C.width := hL.1.2
  have hr' : -C.width < z.1-R.val := by simpa only [Prod.fst_add,sub_eq_add_neg] using hR'.1.1
  have hn := C.width_neck.trans hR
  linarith

/-- The exact paired functional used with the restored derivative in the
augmented operator of the subsequent ordinary-stage inverse proof. -/
def phaseMap (R : NeckRay W) : StripW1p δ (literalPlanes W R) 4 →L[ℝ] (ℝ × ℝ) :=
  (C.left_functional R).prod (C.right_functional R)

theorem exists_phaseMap_rightInverse (R : NeckRay W) (hR : C.neck ≤ R.val) :
    ∃ Q : (ℝ × ℝ) →L[ℝ] StripW1p δ (literalPlanes W R) 4,
      (C.phaseMap R).comp Q = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
  exists_literalPhaseMap_rightInverse C.left C.right hw.1.le R.val (-R.val)
    (cornerTwist (T R)) C.left_normalized C.right_normalized (C.support_disjoint R hR)

theorem phaseMap_surjective (R : NeckRay W) (hR : C.neck ≤ R.val) :
    Surjective (C.phaseMap R) := by
  obtain ⟨Q,hQ⟩ := C.exists_phaseMap_rightInverse R hR
  intro t
  exact ⟨Q t,DFunLike.congr_fun hQ t⟩

/-- The independently supported phase tests have exact codimension two
on the unchanged original weighted source at every later neck. -/
theorem independent (R : NeckRay W) (hR : C.neck ≤ R.val) :
    LinearIndependent ℝ ![C.left_functional R,C.right_functional R] ∧
      IsClosed (C.slice R : Set (StripW1p δ (literalPlanes W R) 4)) ∧
      Module.finrank ℝ (StripW1p δ (literalPlanes W R) 4 ⧸ C.slice R) = 2 := by
  apply literalPhaseFunctional_independent C.left C.right hw.1.le R.val (-R.val)
    (cornerTwist (T R)) C.left_normalized C.right_normalized
  intro z
  by_contra hn
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hn
  have hL := C.left_support (subset_tsupport _ hl)
  have hR' := C.right_support (subset_tsupport _ hr)
  have hl' : z.1+R.val < C.width := hL.1.2
  have hr' : -C.width < z.1-R.val := by simpa only [Prod.fst_add,sub_eq_add_neg] using hR'.1.1
  have hn := C.width_neck.trans hR
  linarith

/-- Smoothness of the physical covector is measured in exactly the
original component's own finite tube frame. -/
theorem left_covector_smooth : ContDiff ℝ ∞ (fun w ↦
    C.left.cutoff w • C.left.covector.comp (leftComponentCoordinate W).symm.toContinuousLinearMap) :=
  C.left.smooth.smul contDiff_const

theorem right_covector_smooth : ContDiff ℝ ∞ (fun w ↦
    C.right.cutoff w • C.right.covector.comp (rightComponentCoordinate W).symm.toContinuousLinearMap) :=
  C.right.smooth.smul contDiff_const

/-- In the original component's actual physical frame, the left test
normalizes its genuine longitudinal derivative to one. -/
theorem left_physical_translation_one
    (S : SpatialStripTube Iₛ (M := Pt) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ W.axes (MixedStageCompatibleCoreMap.ofStrip G u) W.left))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
      (MixedStageCompatibleCoreMap.ofStrip G u) W.left) :
    (∫ w,C.left.cutoff w * C.left.covector ((leftComponentCoordinate W).symm
      ((S.frame 0 w) (mfderiv IP Iₛ (stripMap u.map) w (1,0))))) = 1 := by
  calc
    _ = ∫ w,C.left.cutoff w * C.left.covector (leftPhysicalTranslation W w) := by
      apply integral_congr_ae
      filter_upwards with w
      by_cases hw : w ∈ tsupport C.left.cutoff
      · have hi := C.left.interior hw
        rw [leftPhysicalTranslation,
          mixedStageCompatibleCoreTranslationField_eq_mfderiv G φ W.axes u W.left S hTube hi]
      · rw [image_eq_zero_of_notMem_tsupport hw,zero_mul,zero_mul]
    _ = 1 := C.left_normalized

/-- The same normalization uses the retained output-to-middle bridge on
the right, not an unrelated isometry of that component. -/
theorem right_physical_translation_one
    (S : SpatialStripTube Iₛ (M := Pt) δ
      (mixedStageCompatibleCoreSpatialPlanes G φ W.axes (MixedStageCompatibleCoreMap.ofStrip G v) W.right))
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ W.axes
      (MixedStageCompatibleCoreMap.ofStrip G v) W.right) :
    (∫ w,C.right.cutoff w * C.right.covector ((rightComponentCoordinate W).symm
      ((S.frame 0 w) (mfderiv IP Iₛ (stripMap v.map) w (1,0))))) = 1 := by
  calc
    _ = ∫ w,C.right.cutoff w * C.right.covector (rightPhysicalTranslation W w) := by
      apply integral_congr_ae
      filter_upwards with w
      by_cases hw : w ∈ tsupport C.right.cutoff
      · have hi := C.right.interior hw
        rw [rightPhysicalTranslation,
          mixedStageCompatibleCoreTranslationField_eq_mfderiv G φ W.axes v W.right S hTube hi]
      · rw [image_eq_zero_of_notMem_tsupport hw,zero_mul,zero_mul]
    _ = 1 := C.right_normalized

/-- Dual norm continuity uses the very same twisted weighted gauge as the
equation and correction, not an independently selected domain transport. -/
theorem left_dual_continuous (hW : NeckContinuousFrames W) (a : NeckRay W) :
    Continuous (fun R : (retainedTwistedSourceGauge G φ W hW a).neighborhood ↦
      ((C.left_functional R.val).comp
        (literalSourceTwist W R.val).toContinuousLinearMap).comp
        (((retainedTwistedSourceGauge G φ W hW a).gauge R).sourceEquiv δ hw.1.le 4).toContinuousLinearMap) := by
  have h := continuous_pulled_literalPhaseFunctional
    (retainedTwistedSourceGauge G φ W hW a) C.left hw.1.le
    (fun R ↦ R.val.val) (continuous_subtype_val.comp continuous_subtype_val)
  refine h.congr fun R ↦ ?_
  rw [left_functional,literalSourceTwist,literalPhaseFunctional_comp_twist]

theorem right_dual_continuous (hW : NeckContinuousFrames W) (a : NeckRay W) :
    Continuous (fun R : (retainedTwistedSourceGauge G φ W hW a).neighborhood ↦
      ((C.right_functional R.val).comp
        (literalSourceTwist W R.val).toContinuousLinearMap).comp
        (((retainedTwistedSourceGauge G φ W hW a).gauge R).sourceEquiv δ hw.1.le 4).toContinuousLinearMap) := by
  have h := continuous_pulled_literalPhaseFunctional
    (retainedTwistedSourceGauge G φ W hW a) C.right hw.1.le
    (fun R ↦ -R.val.val) (continuous_subtype_val.comp continuous_subtype_val).neg
  refine h.congr fun R ↦ ?_
  rw [right_functional,literalSourceTwist,literalPhaseFunctional_comp_twist]

end OriginalPairPhysicalPhaseSlices

/-- Construct the fixed physical phases from the true original component
translations, on their same full retained chart regions. -/
theorem nonempty_originalPairPhysicalPhaseSlices
    (hu : u.Nonstationary) (hv : v.Nonstationary) :
    Nonempty (OriginalPairPhysicalPhaseSlices W) := by
  obtain ⟨B,hB,KL,KR,hKLS,hKRS,hKL,hKR⟩ := exists_originalPairPhaseTests W hu hv
  let N := max W.frames.start (B+1)
  have hN : W.frames.start ≤ N := le_max_left _ _
  have hBN : B+1 ≤ N := le_max_right _ _
  obtain ⟨CL,CR,hCLS,hCRS,hCL,hCR⟩ := exists_originalComponentUnionCharts W B N hN hBN
  exact ⟨⟨B,hB,N,hN,hBN,KL,KR,hKLS,hKRS,hKL,hKR,CL,CR,hCLS,hCRS,hCL,hCR⟩⟩

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices.left_physical_translation_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.OriginalPairPhysicalPhaseSlices.left_physical_translation_one

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.nonempty_originalPairPhysicalPhaseSlices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.nonempty_originalPairPhysicalPhaseSlices

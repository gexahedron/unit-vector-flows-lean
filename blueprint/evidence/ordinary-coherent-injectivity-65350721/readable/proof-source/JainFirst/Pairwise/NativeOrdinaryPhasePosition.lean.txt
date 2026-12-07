module

public import JainFirst.Pairwise.NativeOrdinaryPhasePositionKernel
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
public import JainFirst.Analysis.ContinuousShiftRoot
public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.Normed.Group.Uniform
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain

/-! Unique small physical positions for the original ordinary component
phases. A smooth ambient extension is only an analytic tool: the resulting
zero statement uses the original partial charts and their exact covectors. -/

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
local notation "Square" => (ChordInterval × ChordInterval)

/-- Translation with the original component-position sign convention. -/
def physicalShift {P : Type*} [TopologicalSpace P] (a : ℝ) (m : C(Point, P)) : C(Point, P) :=
  ⟨fun z ↦ m (z - (a, 0)), m.continuous.comp (continuous_id.sub continuous_const)⟩

@[simp] theorem physicalShift_apply {P : Type*} [TopologicalSpace P]
    (a : ℝ) (m : C(Point, P)) (z : Point) :
    physicalShift a m z = m (z - (a, 0)) := rfl

@[simp] theorem physicalShift_zero {P : Type*} [TopologicalSpace P]
    (m : C(Point, P)) : physicalShift 0 m = m := by
  apply ContinuousMap.ext
  intro z
  change m (z - (0 : Point)) = m z
  rw [sub_zero]

/-- Physical translation is jointly continuous for compact-open maps. -/
theorem continuous_physicalShift {P : Type*} [TopologicalSpace P] :
    Continuous (fun p : ℝ × C(Point, P) ↦ physicalShift p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.snd.prodMk
    (continuous_snd.sub (continuous_fst.fst.prodMk continuous_const)))

@[simp] theorem physicalShift_shiftedPhysicalMap {P : Type} [MetricSpace P]
    (a b : ℝ) (m : C(Square, P)) :
    physicalShift a (shiftedPhysicalMap b m) = shiftedPhysicalMap (a + b) m := by
  ext z
  change stripMap m ((z - (a, 0)) - (b, 0)) = stripMap m (z - (a + b, 0))
  congr 1
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

/-- A compact-open subbasis proof for a strict norm bound on a compact support. -/
private theorem isOpen_compact_norm_neighbourhood
    {X Y Z : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [NormedAddCommGroup Z]
    (i : Y → Z) (hi : Continuous i) (f : C(X, Y))
    (S : Set X) (hS : IsCompact S) (ρ : ℝ) :
    IsOpen {m : C(X, Y) | ∀ w ∈ S, ‖i (m w) - i (f w)‖ < ρ} := by
  let H : C(X, Y) → C(X, X × Y) := fun m ↦
    ⟨fun w ↦ (w, m w), continuous_id.prodMk m.continuous⟩
  have hH : Continuous H := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.prodMk continuous_eval
  let U : Set (X × Y) := {p | ‖i p.2 - i (f p.1)‖ < ρ}
  have hF : Continuous (fun p : X × Y ↦ ‖i p.2 - i (f p.1)‖) :=
    ((hi.comp continuous_snd).sub (hi.comp (f.continuous.comp continuous_fst))).norm
  have hU : IsOpen U := isOpen_Iio.preimage hF
  exact (ContinuousMap.isOpen_setOfPred_mapsTo hS hU).preimage hH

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

omit [Fintype V] [DecidableEq E] in
/-- Observing a fixed compact test support defines an open physical-map
neighbourhood. No control outside that support is assumed. -/
theorem isOpen_test_neighbourhood (K : InteriorPhaseTest Fibre) (ρ : ℝ) :
    IsOpen {m : C(Point, P) | ∀ w ∈ tsupport K.cutoff,
      ‖ι (m w) - ι (stripMap u.map w)‖ < ρ} := by
  let f : C(Point, P) :=
    ⟨stripMap u.map, SpatialStripTube.continuous_stripMap u.map⟩
  exact isOpen_compact_norm_neighbourhood ι
    (sphereProductInclusion_contMDiff (Dart E)).continuous f
    (tsupport K.cutoff) K.compact.isCompact ρ

/-- A supplied physical chart test has a locally agreeing smooth shift
kernel. The normalization is exactly that of its supplied component test. -/
theorem exists_original_test_kernel
    (hδ : 0 ≤ δ) (K : InteriorPhaseTest Fibre) (chart : PhaseChart)
    (e : Fibre ≃ₗᵢ[ℝ] Fibre) {r : ℝ} (hr : 0 < r)
    (hSource : ∀ w ∈ tsupport K.cutoff, ∀ x ∈ ball (0 : Fibre) r,
      (w,x) ∈ chart.source)
    (hGraph : ∀ w ∈ tsupport K.cutoff, ∀ x ∈ ball (0 : Fibre) r,
      chart (w,x) = (w,mixedStageCompatibleCoreSpatialCompactTube G φ axes m₀ T
        ((stripParameter w.1,chordParameter w.2),e x)))
    (hNorm : (∫ w, K.cutoff w * K.covector (e.symm
      (mixedStageCompatibleCoreTranslationField G φ axes u T w))) = 1) :
    ∃ (H : Point × Amb → ℝ) (U : Set C(Point,P)),
      IsOpen U ∧ shiftedPhysicalMap 0 u.map ∈ U ∧
      (∀ m ∈ U, m ∈ physicalPhaseDomain K chart 0 ∧
        physicalPhase K chart 0 (ContinuousLinearEquiv.refl ℝ Fibre) m =
          stripShiftIntegral H (1,0) (ι ∘ m) 0) ∧
      let F := fun (a : ℝ) (m : C(Point,P)) ↦ stripShiftIntegral H (1,0) (ι ∘ m) a
      F 0 (shiftedPhysicalMap 0 u.map) = 0 ∧
      HasDerivAt (fun a ↦ F a (shiftedPhysicalMap 0 u.map)) 1 0 ∧
      Continuous (uncurry F) ∧
      Continuous (fun p : ℝ × C(Point,P) ↦ deriv (fun a ↦ F a p.2) p.1) := by
  obtain ⟨S,_,hTube,_,_,_,_⟩ := exists_mixedStageCompatibleCore_spatialStripTube G φ axes
    m₀ T δ hδ 1 zero_lt_one
  let r₀ := min S.radius r
  have hr₀ : 0 < r₀ := lt_min S.radius_pos hr
  obtain ⟨ρ,U,Q,hρ,hU,hFeat,hQ,hQ₀,hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m₀ T hr₀
  have hRecoverS : ∀ (p : Square) (y : P),
      ‖ι y - ι (u.map p)‖ < ρ →
        let x := Q (mixedStageCompatibleCoreSpatialFeatures G axes m₀ T p,
          ι y - ι (u.map p))
        x ∈ ball (0 : Fibre) S.radius ∧
          mixedStageCompatibleCoreSpatialCompactTube G φ axes m₀ T (p,x) = y := by
    intro p y hy
    obtain ⟨hx,he⟩ := hRecover p y hy
    exact ⟨ball_subset_ball (min_le_left _ _) hx,he⟩
  let ℓ := K.covector.comp e.symm.toContinuousLinearMap
  obtain ⟨H,_,hHS,hHQ,hF₀,hD₀,hFC,hDC,_⟩ :=
    exists_ordinarySpatialFixedTestKernel G φ axes u T S hTube
      K.cutoff K.smooth K.compact K.interior ℓ hNorm hρ U hU hFeat Q hQ hQ₀ hRecoverS
  let V : Set C(Point,P) := {m | ∀ w ∈ tsupport K.cutoff,
    ‖ι (m w) - ι (stripMap u.map w)‖ < ρ / 2}
  have hV : IsOpen V := isOpen_test_neighbourhood G u K (ρ / 2)
  have hm₀ : shiftedPhysicalMap 0 u.map ∈ V := by
    intro w _
    change ‖ι (stripMap u.map (w - (0 : Point))) - ι (stripMap u.map w)‖ < ρ / 2
    simpa using half_pos hρ
  have hCoordinate (m : C(Point,P)) (hm : m ∈ V) (w : Point)
      (hw : w ∈ tsupport K.cutoff) :
      (w-(0,0),m w) ∈ chart.target ∧
        (chart.symm (w-(0,0),m w)).2 = e.symm
          (Q (mixedStageCompatibleCoreSpatialFeatureMap G axes m₀ T w,
            ι (m w) - ι (stripMap u.map w))) := by
    let p : Square := (stripParameter w.1,chordParameter w.2)
    let x := Q (mixedStageCompatibleCoreSpatialFeatures G axes m₀ T p,
      ι (m w) - ι (u.map p))
    obtain ⟨hx,he⟩ := hRecover p (m w) ((hm w hw).trans (half_lt_self hρ))
    have hxnorm : ‖x‖ < r := (mem_ball_zero_iff.1 hx).trans_le (min_le_right _ _)
    have hsmall : e.symm x ∈ ball (0 : Fibre) r := by
      rw [mem_ball_zero_iff,e.symm.norm_map]
      exact hxnorm
    have hRead : chart (w,e.symm x) = (w,m w) := by
      rw [hGraph w hw (e.symm x) hsmall,e.apply_symm_apply]
      exact congrArg (fun y : P ↦ (w,y)) he
    rw [Prod.mk_zero_zero, sub_zero]
    refine ⟨hRead ▸ chart.map_source (hSource w hw (e.symm x) hsmall),?_⟩
    have hInv : (chart.symm (w,m w)).2 = e.symm x :=
      congrArg Prod.snd ((congrArg (fun y ↦ chart.symm y) hRead).symm.trans
        (chart.left_inv (hSource w hw (e.symm x) hsmall)))
    simpa only [x, p, mixedStageCompatibleCoreSpatialFeatureMap, stripMap] using hInv
  have hAgree (m : C(Point,P)) (hm : m ∈ V) :
      m ∈ physicalPhaseDomain K chart 0 ∧
        physicalPhase K chart 0 (ContinuousLinearEquiv.refl ℝ Fibre) m =
          stripShiftIntegral H (1,0) (ι ∘ m) 0 := by
    refine ⟨fun w hw ↦ (hCoordinate m hm w hw).1,?_⟩
    change (∫ w in tsupport K.cutoff, K.cutoff w * K.covector
      ((chart.symm (w-(0,0),m w)).2) ∂(volume.restrict openStrip)) =
        stripShiftIntegral H (1,0) (ι ∘ m) 0
    rw [Measure.restrict_restrict_of_subset (μ := volume) K.interior]
    simp only [stripShiftIntegral,zero_smul,add_zero,Function.comp_apply]
    calc
      _ = ∫ w in tsupport K.cutoff, H (w,ι (m w)) := by
        apply setIntegral_congr_fun (isClosed_tsupport K.cutoff).measurableSet
        intro w hw
        change K.cutoff w * K.covector ((chart.symm (w-(0,0),m w)).2) =
          H (w,ι (m w))
        rw [(hCoordinate m hm w hw).2]
        exact (hHQ w (ι (m w)) (hm w hw)).symm
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun w hw ↦ hHS w (ι (m w)) hw)
  have hCentre : (⟨stripMap u.map,SpatialStripTube.continuous_stripMap u.map⟩ : C(Point,P)) =
      shiftedPhysicalMap 0 u.map := by
    apply ContinuousMap.ext
    intro w
    change stripMap u.map w = stripMap u.map (w - (0 : Point))
    rw [sub_zero]
  refine ⟨H,V,hV,hm₀,hAgree,?_⟩
  simpa only [hCentre] using And.intro hF₀ (And.intro hD₀ (And.intro hFC hDC))

/-- Local uniqueness applies to the original supplied partial-chart test,
not merely to its smooth ambient extension. -/
theorem exists_original_test_unique_small_shift
    (hδ : 0 ≤ δ) (K : InteriorPhaseTest Fibre) (chart : PhaseChart)
    (e : Fibre ≃ₗᵢ[ℝ] Fibre) {r : ℝ} (hr : 0 < r)
    (hSource : ∀ w ∈ tsupport K.cutoff, ∀ x ∈ ball (0 : Fibre) r,
      (w,x) ∈ chart.source)
    (hGraph : ∀ w ∈ tsupport K.cutoff, ∀ x ∈ ball (0 : Fibre) r,
      chart (w,x) = (w,mixedStageCompatibleCoreSpatialCompactTube G φ axes m₀ T
        ((stripParameter w.1,chordParameter w.2),e x)))
    (hNorm : (∫ w, K.cutoff w * K.covector (e.symm
      (mixedStageCompatibleCoreTranslationField G φ axes u T w))) = 1) :
    ∃ ε > (0 : ℝ), ∃ U : Set C(Point,P), IsOpen U ∧
      shiftedPhysicalMap 0 u.map ∈ U ∧ ∀ m ∈ U,
        (∀ a : ℝ, |a| ≤ ε → physicalShift a m ∈ physicalPhaseDomain K chart 0) ∧
        ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
          physicalPhase K chart 0 (ContinuousLinearEquiv.refl ℝ Fibre) (physicalShift a m) = 0 →
          physicalPhase K chart 0 (ContinuousLinearEquiv.refl ℝ Fibre) (physicalShift b m) = 0 →
          a = b := by
  obtain ⟨H,V,hV,hmV,hAgree,hF₀,hD₀,hFC,hDC⟩ :=
    exists_original_test_kernel G φ axes u T hδ K chart e hr hSource hGraph hNorm
  let F (a : ℝ) (m : C(Point,P)) := stripShiftIntegral H (1,0) (ι ∘ m) a
  let centreMap := shiftedPhysicalMap 0 u.map
  obtain ⟨ε₀,hε₀,U₀,hU₀,hmU₀,root,_,_,hRoot⟩ :=
    exists_continuous_unique_small_shift F hFC hDC hF₀ (by rw [hD₀.deriv]; norm_num)
  have hOpen : IsOpen ((fun p : ℝ × C(Point,P) ↦ physicalShift p.1 p.2) ⁻¹' V) :=
    hV.preimage continuous_physicalShift
  have hmOpen : ((0 : ℝ),centreMap) ∈
      (fun p : ℝ × C(Point,P) ↦ physicalShift p.1 p.2) ⁻¹' V := by simpa using hmV
  obtain ⟨R,hR,W,hW,hRW⟩ := mem_nhds_prod_iff.1 (hOpen.mem_nhds hmOpen)
  obtain ⟨ρ,hρ,hρR⟩ := Metric.mem_nhds_iff.1 hR
  obtain ⟨W₀,hW₀W,hW₀,hmW₀⟩ := mem_nhds_iff.1 hW
  let ε := min ε₀ (ρ / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hρ)
  let U := U₀ ∩ W₀
  have hShiftV (m : C(Point,P)) (hm : m ∈ U) (a : ℝ) (ha : |a| ≤ ε) :
      physicalShift a m ∈ V := by
    have hMem : (a,m) ∈ R ×ˢ W := by
      refine ⟨hρR ?_,hW₀W hm.2⟩
      rw [mem_ball_zero_iff,Real.norm_eq_abs]
      exact ha.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ))
    exact hRW hMem
  have hIntegral (a : ℝ) (m : C(Point,P)) :
      stripShiftIntegral H (1,0) (ι ∘ physicalShift a m) 0 = F (-a) m := by
    simp only [stripShiftIntegral,zero_smul,add_zero,Function.comp_apply,physicalShift_apply,F]
    apply integral_congr_ae
    filter_upwards with z
    have he : z-(a,0) = z+(-a) • ((1,0) : Point) := by
      ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
    exact congrArg (fun w : Point ↦ H (z,ι (m w))) he
  refine ⟨ε,hε,U,hU₀.inter hW₀,⟨hmU₀,hmW₀⟩,?_⟩
  intro m hm
  refine ⟨fun a ha ↦ (hAgree _ (hShiftV m hm a ha)).1,?_⟩
  intro a b ha hb hpa hpb
  have hFa : F (-a) m = 0 := by
    rw [← hIntegral a m,← (hAgree _ (hShiftV m hm a ha)).2]
    exact hpa
  have hFb : F (-b) m = 0 := by
    rw [← hIntegral b m,← (hAgree _ (hShiftV m hm b hb)).2]
    exact hpb
  have hSmall (s : ℝ) (hs : |s| ≤ ε) : -s ∈ Icc (-ε₀) ε₀ := by
    apply abs_le.1
    simpa only [abs_neg] using hs.trans (min_le_left _ _)
  have haRoot := (hRoot m hm.1).2.2 (-a) (hSmall a ha) hFa
  have hbRoot := (hRoot m hm.1).2.2 (-b) (hSmall b hb) hFb
  linarith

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

/-- The left position is locally unique for the exact original fixed test,
including at the empty stage. -/
theorem exists_left_unique_small_physical_shift :
    ∃ ε > (0 : ℝ), ∃ U : Set C(Point,Pt), IsOpen U ∧
      shiftedPhysicalMap 0 u.map ∈ U ∧ ∀ m ∈ U,
        (∀ a : ℝ, |a| ≤ ε → physicalShift a m ∈ C.left_domain) ∧
        ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
          C.left_phase (physicalShift a m) = 0 →
          C.left_phase (physicalShift b m) = 0 → a = b := by
  let R : Ici C.neck := ⟨C.neck,mem_Ici.mpr le_rfl⟩
  apply exists_original_test_unique_small_shift G φ W.axes u W.left hw.1.le
    C.left C.left_chart (leftComponentCoordinate W)
    (originalTubeOnRay W C.start_le R).radius_pos
  · intro w hw x hx
    rw [C.left_source]
    exact ⟨C.left_support hw,⟨R,hx⟩⟩
  · intro w _ x _
    rw [C.left_graph]
    exact congrArg (fun y : Pt ↦ (w,y)) (leftTube_component W w x)
  · exact C.left_normalized

/-- The right position uses the same fixed output-to-middle transport as
the original phase slice, at every ordinary stage. -/
theorem exists_right_unique_small_physical_shift :
    ∃ ε > (0 : ℝ), ∃ U : Set C(Point,Pt), IsOpen U ∧
      shiftedPhysicalMap 0 v.map ∈ U ∧ ∀ m ∈ U,
        (∀ a : ℝ, |a| ≤ ε → physicalShift a m ∈ C.right_domain) ∧
        ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
          C.right_phase (physicalShift a m) = 0 →
          C.right_phase (physicalShift b m) = 0 → a = b := by
  let R : Ici C.neck := ⟨C.neck,mem_Ici.mpr le_rfl⟩
  apply exists_original_test_unique_small_shift G φ W.axes v W.right hw.1.le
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

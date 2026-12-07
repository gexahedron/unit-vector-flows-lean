module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.Normed.Group.Uniform
public import JainFirst.Pairwise.NativeTrinePhasePositionKernel
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlices
public import JainFirst.Analysis.ContinuousShiftRoot
import all JainFirst.Pairwise.TrineSpatialResidualDomain

/-!
# Local phase positions for the retained trine tests

The physical phase is exactly the original partial-chart readout. A smooth
extension is used only to establish differentiability in the translation
variable. On one open neighbourhood of the original physical component and
one fixed small shift interval it agrees with that original phase. Thus its
simple zero gives uniqueness of the original phase position, with no new
phase, component, weighted chart or correction chosen.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "Amb" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => trineSpatialInclusion
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Translation of an already physical continuous map, with the convention
of `shiftedPhysicalMap`: the argument is `z - (a, 0)`. -/
def physicalShift (a : ℝ) (m : C(Point, P)) : C(Point, P) :=
  ⟨fun z ↦ m (z - (a, 0)), m.continuous.comp (continuous_id.sub continuous_const)⟩

@[simp] theorem physicalShift_apply (a : ℝ) (m : C(Point, P)) (z : Point) :
    physicalShift a m z = m (z - (a, 0)) := rfl

@[simp] theorem physicalShift_zero (m : C(Point, P)) : physicalShift 0 m = m := by
  apply ContinuousMap.ext
  intro z
  change m (z - (0 : Point)) = m z
  rw [sub_zero]

/-- Physical translation is jointly continuous for compact-open maps. -/
theorem continuous_physicalShift :
    Continuous (fun p : ℝ × C(Point, P) ↦ physicalShift p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp (continuous_fst.snd.prodMk
    (continuous_snd.sub (continuous_fst.fst.prodMk continuous_const)))

@[simp] theorem physicalShift_shiftedPhysicalMap (a b : ℝ) (m : C(Square, P)) :
    physicalShift a (shiftedPhysicalMap b m) = shiftedPhysicalMap (a + b) m := by
  apply ContinuousMap.ext
  intro z
  change stripMap m ((z - (a, 0)) - (b, 0)) = stripMap m (z - (a + b, 0))
  congr 1
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub] <;> ring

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

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {q : Floer.SplitProduct.IsolatedStrip input output} {δ r : ℝ}
  {A : TrineHeightIsolatedGluingData q δ}

namespace OriginalComponentPhase

variable (K : OriginalComponentPhase A r)

/-- A compact observation neighbourhood is open in the physical compact-open
topology. Only values on the original phase-test support are constrained. -/
theorem isOpen_support_neighbourhood (ρ : ℝ) :
    IsOpen {m : C(Point, P) | ∀ w ∈ tsupport K.test.cutoff,
      ‖ι (m w) - ι (stripMap A.representative.map w)‖ < ρ} := by
  let reference : C(Point, P) :=
    ⟨stripMap A.representative.map,
      SpatialStripTube.continuous_stripMap A.representative.map⟩
  have hι : Continuous (ι : P → Amb) := contMDiff_trineSpatialInclusion.continuous
  exact isOpen_compact_norm_neighbourhood (ι : P → Amb) hι reference
    (tsupport K.test.cutoff) K.test.compact.isCompact ρ

/-- The same retained physical phase agrees locally with a smooth compactly
supported kernel whose translation derivative is normalized to one. The
positive-shift kernel convention corresponds to `physicalShift (-a)`. -/
theorem exists_retained_phase_kernel (hr : 0 < r) :
    ∃ (H : Point × Amb → ℝ) (V : Set C(Point, P)),
      IsOpen V ∧ shiftedPhysicalMap 0 A.representative.map ∈ V ∧
      (∀ m ∈ V, m ∈ K.domain ∧
        K.phase m = stripShiftIntegral H (1, 0) (ι ∘ m) 0) ∧
      let F := fun (a : ℝ) (m : C(Point, P)) ↦
        stripShiftIntegral H (1, 0) (ι ∘ m) a
      F 0 (shiftedPhysicalMap 0 A.representative.map) = 0 ∧
      HasDerivAt (fun a ↦ F a (shiftedPhysicalMap 0 A.representative.map)) 1 0 ∧
      Continuous (uncurry F) ∧
      Continuous (fun p : ℝ × C(Point, P) ↦ deriv (fun a ↦ F a p.2) p.1) := by
  let S := A.component.tube
  let N := ‖K.alignment.symm.toContinuousLinearMap‖ + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let r₀ := min S.radius (r / N)
  have hr₀ : 0 < r₀ := lt_min S.radius_pos (div_pos hr hN)
  obtain ⟨ρ, U, Q, hρ, hU, hFeat, hQ, hQ₀, hRecover⟩ :=
    exists_trineSpatialInverseCoordinates A.representative.map A.transport hr₀
  have hRecoverS : ∀ (p : Square) (y : P),
      ‖ι y - ι (A.representative.map p)‖ < ρ →
        let x := Q (trineSpatialFeatures A.representative.map A.transport p,
          ι y - ι (A.representative.map p))
        x ∈ ball (0 : Fibre) S.radius ∧
          trineSpatialCompactTube A.representative.map A.transport (p, x) = y := by
    intro p y hy
    obtain ⟨hx, he⟩ := hRecover p y hy
    exact ⟨(ball_subset_ball (min_le_left _ _)) hx, he⟩
  obtain ⟨H, _, hHS, hHQ, hF₀, hD₀, hFC, hDC, _⟩ :=
    exists_trineSpatialFixedTestKernel A.representative A.transport S A.component.tube_literal
      K.test.cutoff K.test.smooth K.test.compact K.test.interior K.test.covector
      K.translation_one hρ U hU hFeat Q hQ hQ₀ hRecoverS
  let V : Set C(Point, P) := {m | ∀ w ∈ tsupport K.test.cutoff,
    ‖ι (m w) - ι (stripMap A.representative.map w)‖ < ρ / 2}
  have hV : IsOpen V := K.isOpen_support_neighbourhood (ρ / 2)
  have hm₀ : shiftedPhysicalMap 0 A.representative.map ∈ V := by
    intro w _
    change ‖ι (stripMap A.representative.map (w - (0 : Point))) -
      ι (stripMap A.representative.map w)‖ < ρ / 2
    simpa using half_pos hρ
  have hCoordinate (m : C(Point, P)) (hm : m ∈ V) (w : Point)
      (hw : w ∈ tsupport K.test.cutoff) :
      (w - (K.offset, 0), m w) ∈ K.chart.target ∧
      K.alignment (K.chart.symm (w - (K.offset, 0), m w)).2 =
        Q (trineSpatialResidualFeatureMap A.representative.map A.transport w,
          ι (m w) - ι (stripMap A.representative.map w)) := by
    let p : Square := (stripParameter w.1, chordParameter w.2)
    let x := Q (trineSpatialFeatures A.representative.map A.transport p,
      ι (m w) - ι (A.representative.map p))
    obtain ⟨hx, he⟩ := hRecover p (m w) ((hm w hw).trans (half_lt_self hρ))
    have hxnorm : ‖x‖ < r / N :=
      (mem_ball_zero_iff.1 hx).trans_le (min_le_right _ _)
    have hsmall : K.alignment.symm x ∈ ball (0 : Fibre) r := by
      apply mem_ball_zero_iff.2
      calc
        ‖K.alignment.symm x‖ ≤ ‖K.alignment.symm.toContinuousLinearMap‖ * ‖x‖ :=
          K.alignment.symm.toContinuousLinearMap.le_opNorm x
        _ ≤ N * ‖x‖ := mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (norm_nonneg _)
        _ < r := by nlinarith [(lt_div_iff₀ hN).1 hxnorm]
    have htube : A.component.tube.tube (w, x) = m w := by
      rw [← A.component.tube.compactTube_pullback, A.component.tube_literal]
      exact he
    obtain ⟨hSrc, hGraph⟩ := K.tubular_graph w hw (K.alignment.symm x) hsmall
    have hRead : K.chart (w - (K.offset, 0), K.alignment.symm x) =
        (w - (K.offset, 0), m w) := by
      simpa only [K.alignment.apply_symm_apply, htube] using hGraph
    refine ⟨hRead ▸ K.chart.map_source hSrc, ?_⟩
    have hInv := K.inverse_coordinate w hw (K.alignment.symm x) hsmall
    simp only [K.alignment.apply_symm_apply, htube] at hInv
    simpa only [x, p, trineSpatialResidualFeatureMap, stripMap] using hInv
  have hAgree (m : C(Point, P)) (hm : m ∈ V) :
      m ∈ K.domain ∧ K.phase m = stripShiftIntegral H (1, 0) (ι ∘ m) 0 := by
    refine ⟨fun w hw ↦ (hCoordinate m hm w hw).1, ?_⟩
    change (∫ w in tsupport K.test.cutoff,
      K.test.cutoff w * K.test.covector
        (K.alignment (K.chart.symm (w - (K.offset, 0), m w)).2)
      ∂(volume.restrict openStrip)) = stripShiftIntegral H (1, 0) (ι ∘ m) 0
    rw [Measure.restrict_restrict_of_subset (μ := volume) K.test.interior]
    simp only [stripShiftIntegral, zero_smul, add_zero, Function.comp_apply]
    calc
      _ = ∫ w in tsupport K.test.cutoff, H (w, ι (m w)) := by
        apply setIntegral_congr_fun (isClosed_tsupport K.test.cutoff).measurableSet
        intro w hw
        change K.test.cutoff w * K.test.covector
          (K.alignment (K.chart.symm (w - (K.offset, 0), m w)).2) = H (w, ι (m w))
        rw [(hCoordinate m hm w hw).2]
        exact (hHQ w (ι (m w)) (hm w hw)).symm
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun w hw ↦ hHS w (ι (m w)) hw)
  have hCentre : (⟨stripMap A.representative.map,
      SpatialStripTube.continuous_stripMap A.representative.map⟩ : C(Point, P)) =
        shiftedPhysicalMap 0 A.representative.map := by
    apply ContinuousMap.ext
    intro w
    change stripMap A.representative.map w =
      stripMap A.representative.map (w - (0 : Point))
    rw [sub_zero]
  refine ⟨H, V, hV, hm₀, hAgree, ?_⟩
  simpa only [hCentre] using And.intro hF₀ (And.intro hD₀ (And.intro hFC hDC))

/-- The two original component tests have locally unique physical positions.
This conclusion concerns the original partial-chart phase and includes its
domain, uniformly over one compact-open neighbourhood of the original map. -/
theorem exists_unique_small_physical_shift (hr : 0 < r) :
    ∃ ε > (0 : ℝ), ∃ U : Set C(Point, P), IsOpen U ∧
      shiftedPhysicalMap 0 A.representative.map ∈ U ∧
      ∀ m ∈ U,
        (∀ a : ℝ, |a| ≤ ε → physicalShift a m ∈ K.domain) ∧
        ∀ a b : ℝ, |a| ≤ ε → |b| ≤ ε →
          K.phase (physicalShift a m) = 0 →
          K.phase (physicalShift b m) = 0 → a = b := by
  obtain ⟨H, V, hV, hmV, hAgree, hF₀, hD₀, hFC, hDC⟩ :=
    K.exists_retained_phase_kernel hr
  let F (a : ℝ) (m : C(Point, P)) := stripShiftIntegral H (1, 0) (ι ∘ m) a
  let m₀ := shiftedPhysicalMap 0 A.representative.map
  obtain ⟨ε₀, hε₀, U₀, hU₀, hmU₀, root, _, _, hRoot⟩ :=
    exists_continuous_unique_small_shift F hFC hDC hF₀ (by rw [hD₀.deriv]; norm_num)
  have hOpen : IsOpen ((fun p : ℝ × C(Point, P) ↦ physicalShift p.1 p.2) ⁻¹' V) :=
    hV.preimage continuous_physicalShift
  have hmOpen : ((0 : ℝ), m₀) ∈
      (fun p : ℝ × C(Point, P) ↦ physicalShift p.1 p.2) ⁻¹' V := by
    simpa using hmV
  obtain ⟨R, hR, W, hW, hRW⟩ := mem_nhds_prod_iff.1 (hOpen.mem_nhds hmOpen)
  obtain ⟨ρ, hρ, hρR⟩ := Metric.mem_nhds_iff.1 hR
  obtain ⟨W₀, hW₀W, hW₀, hmW₀⟩ := mem_nhds_iff.1 hW
  let ε := min ε₀ (ρ / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hρ)
  let U := U₀ ∩ W₀
  have hShiftV (m : C(Point, P)) (hm : m ∈ U) (a : ℝ) (ha : |a| ≤ ε) :
      physicalShift a m ∈ V := by
    have hMem : (a, m) ∈ R ×ˢ W := by
      refine ⟨hρR ?_, hW₀W hm.2⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact ha.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ))
    exact hRW hMem
  have hIntegral (a : ℝ) (m : C(Point, P)) :
      stripShiftIntegral H (1, 0) (ι ∘ physicalShift a m) 0 = F (-a) m := by
    simp only [stripShiftIntegral, zero_smul, add_zero, Function.comp_apply, physicalShift_apply, F]
    apply integral_congr_ae
    filter_upwards with z
    have he : z - (a, 0) = z + (-a) • ((1, 0) : Point) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    exact congrArg (fun w : Point ↦ H (z, ι (m w))) he
  refine ⟨ε, hε, U, hU₀.inter hW₀, ⟨hmU₀, hmW₀⟩, ?_⟩
  intro m hm
  refine ⟨fun a ha ↦ (hAgree _ (hShiftV m hm a ha)).1, ?_⟩
  intro a b ha hb hpa hpb
  have hFa : F (-a) m = 0 := by
    rw [← hIntegral a m, ← (hAgree _ (hShiftV m hm a ha)).2]
    exact hpa
  have hFb : F (-b) m = 0 := by
    rw [← hIntegral b m, ← (hAgree _ (hShiftV m hm b hb)).2]
    exact hpb
  have hSmall (s : ℝ) (hs : |s| ≤ ε) : -s ∈ Icc (-ε₀) ε₀ := by
    apply abs_le.1
    simpa only [abs_neg] using hs.trans (min_le_left _ _)
  have haRoot := (hRoot m hm.1).2.2 (-a) (hSmall a ha) hFa
  have hbRoot := (hRoot m hm.1).2.2 (-b) (hSmall b hb) hFb
  linarith

end OriginalComponentPhase

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

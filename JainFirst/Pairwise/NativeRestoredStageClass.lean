module

public import JainFirst.Pairwise.NativeRestoredStageNative
public import JainFirst.Pairwise.NativeRestoredStageClassClocks
public import JainFirst.Pairwise.NativeGraphBreakRetracts
public import JainFirst.Floer.StripBreakClassConservation
import all JainFirst.Pairwise.NativeGraphBreakRetracts
import all JainFirst.Floer.SignedSquareHomotopy
import all JainFirst.Floer.SignedSquareReparametrization
import all JainFirst.Floer.StripClassConcatenation
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation

/-!
# The actual proper-stage correction class

Actual original graph-brane neighbourhood retractions and the full-chord
pregluing clock give a relative homotopy to the genuine sewn square. Radial
contraction within the original retained tube carries that same integral
class to every regional correction. Native recovery is constructed from a
zero, not supplied independently. The nonlinear existence of those zeros
and the protected empty-stage product comparison remain separate.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => Dt → UnitSphere
local notation "Fibre" => Dt → EuclideanSpace ℝ (Fin 2)
local notation "Iₛ" => sphereProductModel Dt
local notation "Chart" => PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Pt Fibre ∞
local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {stage : Finset E} {D : StripData (sphereProductForm (Dart E))}
  {input middle output : mixedStageChord G D stage}

local notation "Labels" => stripLabels G.vertexConstraint (edgeStage stage)

include φ

/-- The literal preglue, after a constructed end-fixing length clock,
is homotopic to the actual sewn square through maps with the two original
curved boundary conditions and the full exterior chord paths fixed. -/
theorem eventually_stagePreglue_relative_concatenation
    (u : Strip D middle output) (v : Strip D input middle) (ψ : Chart)
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ m : C(Square,Pt),
      EqOn (stripMap m)
        (chordFlowChartPreglue D (sphereProductForm_isSymplectic (Dart E)) u v ψ ℓ) Floer.closedStrip →
      (∀ t : CI, m (chordStart,t) = output.val t) →
      (∀ t : CI, m (chordFinish,t) = input.val t) →
      (∀ s : CI, m (s,chordStart) ∈ G.vertexConstraint) →
      (∀ s : CI, m (s,chordFinish) ∈ (edgeStage stage)) →
      ∃ q : C(CI,CI), q 0 = 0 ∧ q 1 = 1 ∧
        ∃ H : (m.comp (squareLengthReparam q)).Homotopy (u.concatenationMap v),
          (∀ τ s, H (τ,(s,0)) ∈ G.vertexConstraint) ∧
          (∀ τ s, H (τ,(s,1)) ∈ (edgeStage stage)) ∧
          (∀ τ t, H (τ,(0,t)) = output.val t) ∧
          (∀ τ t, H (τ,(1,t)) = input.val t) := by
  obtain ⟨retracts⟩ := GraphCoefficients.exists_stageSquareNeighborhoodRetracts G φ stage
  have hcV := GraphCoefficients.compact_of_compact_parameter
    (GraphCoefficients.vertexParam G φ) (GraphCoefficients.vertexParam_surjective G φ)
  have hcS := GraphCoefficients.compact_of_compact_parameter
    (GraphCoefficients.stageParam stage) (GraphCoefficients.stageParam_surjective stage)
  obtain ⟨ε,hε,hHomotopy⟩ := retracts.exists_pos_fixed_end_homotopy
    hcV hcS
  filter_upwards [eventually_stagePreglue_close_concatenation u v ψ hm hzero hε]
    with ℓ hClock m hmap hOut hIn hLower hUpper
  obtain ⟨q,hq₀,hq₁,hClose⟩ := hClock m hmap hOut hIn
  let W := m.comp (squareLengthReparam q)
  have hW₀ (s : CI) : W (s,0) ∈ G.vertexConstraint := hLower (q s)
  have hW₁ (s : CI) : W (s,1) ∈ (edgeStage stage) := hUpper (q s)
  obtain ⟨H,hL,hU,hFixed⟩ := hHomotopy W (u.concatenationMap v) hW₀ hW₁
    (u.concatenationMap_lower v) (u.concatenationMap_upper v)
    ((ContinuousMap.dist_lt_iff hε).mp hClose)
  have hWout (t : CI) : W (0,t) = output.val t := by
    change m (q 0,t) = _
    rw [hq₀]
    exact hOut t
  have hWin (t : CI) : W (1,t) = input.val t := by
    change m (q 1,t) = _
    rw [hq₁]
    exact hIn t
  refine ⟨q,hq₀,hq₁,H,hL,hU,?_,?_⟩
  · intro τ t
    exact (hFixed 0 (fun t ↦ (hWout t).trans (u.concatenationMap_start v t).symm)
      τ t).trans (hWout t)
  · intro τ t
    exact (hFixed 1 (fun t ↦ (hWin t).trans (u.concatenationMap_finish v t).symm)
      τ t).trans (hWin t)

/-- Actual pregluing has the sum of the two signed integral classes.
The left strip runs from the exterior output to the matching chord in
the compact-square convention; the right strip follows it. -/
theorem eventually_stagePreglue_signedSquareClass_eq_add
    (u : Strip D middle output) (v : Strip D input middle) (ψ : Chart)
    (hm : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (m : C(Square,Pt))
      (_hmap : EqOn (stripMap m)
        (chordFlowChartPreglue D (sphereProductForm_isSymplectic (Dart E)) u v ψ ℓ) Floer.closedStrip)
      (_hOut : ∀ t : CI, m (chordStart,t) = output.val t)
      (_hIn : ∀ t : CI, m (chordFinish,t) = input.val t)
      (hLower : ∀ s : CI, m (s,chordStart) ∈ G.vertexConstraint)
      (hUpper : ∀ s : CI, m (s,chordFinish) ∈ (edgeStage stage)),
      signedSquareClass Labels false true m hLower hUpper = u.polygonClass+v.polygonClass := by
  filter_upwards [eventually_stagePreglue_relative_concatenation G φ u v ψ hm hzero]
    with ℓ hℓ m hmap hOut hIn hLower hUpper
  obtain ⟨q,hq₀,hq₁,H,hL,hU,hO,hI⟩ := hℓ m hmap hOut hIn hLower hUpper
  have hClass := signedSquareClass_eq_of_fixed_end_homotopy Labels false true
    (m.comp (squareLengthReparam q)) (u.concatenationMap v)
    (fun s ↦ hLower (q s)) (fun s ↦ hUpper (q s))
    (u.concatenationMap_lower v) (u.concatenationMap_upper v)
    H output.val input.val hL hU hO hI
  have hReparam := signedSquareClass_length_reparam Labels false true m hLower hUpper q hq₀ hq₁
  have hSewn : signedSquareClass Labels false true (u.concatenationMap v)
      (u.concatenationMap_lower v) (u.concatenationMap_upper v) =
      u.polygonClass+v.polygonClass := by
    rw [← openSquareClass_eq_signedSquareClass]
    exact u.concatenationClass_eq_add v
  exact hReparam.symm.trans (hClass.trans hSewn)

section Retained

variable {axes₀ : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes₀ F aL) {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)

/-- At a proper stage, the unchanged construction certificate reads back
as the literal chord-flow chart preglue chosen before the neck length. -/
theorem originalConstruction_proper_literal
    (hs : stage ≠ ∅) {R : ℝ} {m : C(Square, Pt)}
    (h : OriginalConstruction G φ P stage input middle output u v R m) :
    PhysicalPreglue G φ P (selectedChart G φ P hs middle) u v R m := by
  cases h with
  | base Q => exact (hs rfl).elim
  | height _ h => exact h

/-- The literal corrected physical map has an actual end-fixing relative
homotopy to the genuine sewn square. This stronger statement also permits
transport to the Hamiltonian final frame without a new class premise. -/
theorem eventually_restoredPreglue_region_relative_concatenation
    (hs : stage ≠ ∅) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (B : RestoredPreglue G φ P u v R δ)
      (b : StripW1p δ B.nativeChart.planes 4) (_hb : b ∈ B.nativeChart.region),
      ∃ q : C(CI, CI), q 0 = 0 ∧ q 1 = 1 ∧
        ∃ H : ((B.nativeChart.map b).comp (squareLengthReparam q)).Homotopy
            (u.concatenationMap v),
          (∀ τ s, H (τ, (s, 0)) ∈ G.vertexConstraint) ∧
          (∀ τ s, H (τ, (s, 1)) ∈ edgeStage stage) ∧
          (∀ τ t, H (τ, (0, t)) = output.val t) ∧
          (∀ τ t, H (τ, (1, t)) = input.val t) := by
  let c := selectedChart G φ P hs middle
  filter_upwards [eventually_stagePreglue_relative_concatenation G φ
    u v c.chart c.center_mem c.center_zero] with R hR B b hb
  have hm := originalConstruction_proper_literal G φ P u v hs B.construction
  obtain ⟨q, hq₀, hq₁, K, hKL, hKU, hKO, hKI⟩ :=
    hR B.map hm.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1
  obtain ⟨L, _, _, hLO, hLI, hLB⟩ :=
    restoredPreglue_region_relative_homotopy G φ B hδ b hb
  let L' := (L.cast B.nativeChart_center rfl).symm.compContinuousMap (squareLengthReparam q)
  let H := L'.trans K
  refine ⟨q, hq₀, hq₁, H, ?_, ?_, ?_, ?_⟩
  · intro τ s
    dsimp only [H]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hLB _ false (q s)
    · exact hKL _ s
  · intro τ s
    dsimp only [H]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hLB _ true (q s)
    · exact hKU _ s
  · intro τ t
    dsimp only [H]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change L (_, (q 0, t)) = _
      rw [hq₀]
      exact hLO _ t
    · exact hKO _ t
  · intro τ t
    dsimp only [H]
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · change L (_, (q 1, t)) = _
      rw [hq₁]
      exact hLI _ t
    · exact hKI _ t

/-- One eventual threshold, chosen before the original restored frame and
the correction state, gives integral class addition throughout its region. -/
theorem eventually_restoredPreglue_region_class_add
    (hs : stage ≠ ∅) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (B : RestoredPreglue G φ P u v R δ)
      (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region),
      signedSquareClass (stripLabels G.vertexConstraint (edgeStage stage)) false true
        (B.nativeChart.map b)
        (restoredPreglue_region_boundary G φ B hδ b hb false)
        (restoredPreglue_region_boundary G φ B hδ b hb true) =
      u.polygonClass + v.polygonClass := by
  let c := selectedChart G φ P hs middle
  filter_upwards [eventually_stagePreglue_signedSquareClass_eq_add G φ
    u v c.chart c.center_mem c.center_zero] with R hR B b hb
  have hm := originalConstruction_proper_literal G φ P u v hs B.construction
  exact (restoredPreglue_region_class_eq G φ B hδ b hb).trans
    (hR B.map hm.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1)

/-- Every constructed native recovery of a supplied original proper-stage
zero has the sum of the two original integral classes. -/
theorem eventually_restoredPreglue_nativeStrip_class_add
    (hs : stage ≠ ∅) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (B : RestoredPreglue G φ P u v R δ)
      (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
      (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
      (hz : B.nativeChart.sectionMap b = 0),
      (restoredPreglue_nativeStrip G φ B hδ hH b hb hz).polygonClass =
        u.polygonClass + v.polygonClass := by
  filter_upwards [eventually_restoredPreglue_region_class_add G φ P u v hs hδ.le]
    with R hR B hH b hb hz
  rw [Strip.polygonClass_eq_signedSquareClass]
  exact hR B b hb

/-- The same retained uniformly framed family needs no additional class,
convergence, Hamiltonian equality or native recovery premise. -/
theorem eventually_retainedFrames_nativeStrip_class_add
    (hs : stage ≠ ∅) {δ : ℝ} {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v) :
    ∀ᶠ R : ℝ in atTop, ∀ (hR : W.frames.start ≤ R)
      (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
      (hb : b ∈ (W.restored R hR).nativeChart.region)
      (hz : (W.restored R hR).nativeChart.sectionMap b = 0),
      (retainedFrames_nativeStrip G φ W R hR b hb hz).polygonClass =
        u.polygonClass + v.polygonClass := by
  filter_upwards [eventually_restoredPreglue_region_class_add G φ P u v hs hw.1.le]
    with R hR hNeck b hb hz
  rw [Strip.polygonClass_eq_signedSquareClass]
  exact hR (W.restored R hNeck) b hb

end Retained

end JainFirst.Pairwise.NativeRestoredStage

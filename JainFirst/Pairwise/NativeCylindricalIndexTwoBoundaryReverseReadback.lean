module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackSelectedExterior
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackExterior
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedPhysicalPatches
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTraceRecovery
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNeckBall
public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTubeRecovery
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Thickening
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
# Reverse readback on the literal cylindrical splice

The finite feature ball is opened in its target, not merely proved
injective in its source. Reverse traces use an estimate on both actual
branches. Actual strip tails are only used to produce regional
Sobolev membership: the tail constants and thresholds may depend on
the given strip and on its translation. There is deliberately no assertion
of uniform convergence in the growing weighted norm and no phase choice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Pointwise Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section SelectedMiddle

open CoefficientAssembly JainFirst.Analysis
open scoped BoundedContinuousFunction

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(Sq,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  (h₀ : ∀ t, u₀ (t,chordStart) ∈ range j₀) (h₁ : ∀ t, u₀ (t,chordFinish) ∈ range j₁)
  (k₀ : ∀ t, v₀ (t,chordStart) ∈ range j₀) (k₁ : ∀ t, v₀ (t,chordFinish) ∈ range j₁)
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u₀ Fr₀.frame h₀ h₁))
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ v₀ Fr₁.frame k₀ k₁))
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E)

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "a" => (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix)
local notation "b" => (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ S T eL eR B ℓ)
local notation "Φ" ℓ:max => (DirectSplice.coordinate ψ S T eL eR ℓ)
local notation "Γ" ℓ:max => (DirectSplice.movingFrame ψ S T eL eR ℓ)
local notation "ζ" ℓ:max => (spatialSpliceMiddleFeature left right ℓ)
local notation "spliceAt" ℓ:max => (DirectSplice.tube ψ S T eL eR ℓ)
local notation "time" x => (if x then (1:ℝ) else 0)
set_option quotPrecheck false in
local notation "L" x => (if x then range j₁ else range j₀)
local notation "Ω" => (reverseReadbackPiece none)

/-- Literal reader and reverse trace for the selected buffered neck.
The proof consumes the original endpoint Jacobian stored in N. The
outside planes at the two seams are the very same comap planes by
the growing trace-compatibility theorem. -/
theorem exists_selected_reverseMiddlePiece
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    {F₀ F₁ : Feat × E → E} {U₀ U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hRead₀ : ∀ q x, x ∈ ball (0:E) T₀.radius → F₀ (a q,x) = ψ (T₀.tube (q,x)))
    (hRead₁ : ∀ q x, x ∈ ball (0:E) T₁.radius → F₁ (b q,x) = ψ (T₁.tube (q,x)))
    (hSource₀ : ∀ q x, x ∈ ball (0:E) T₀.radius → (a q,x) ∈ U₀ → T₀.tube (q,x) ∈ ψ.source)
    (hSource₁ : ∀ q x, x ∈ ball (0:E) T₁.radius → (b q,x) ∈ U₁ → T₁.tube (q,x) ∈ ψ.source)
    (hChart : ball (0:E) rChart ⊆ ψ.target)
    (hFlat : ∀ side, ψ.toOpenPartialHomeomorph.IsImage (L side) (B side))
    {ρ rad : ℝ} (hρ : 0 < ρ) (hrad : 0 < rad) (hρN : ρ ≤ N.radius)
    (hRadL : MapsTo eL (ball (0:E) ρ) (ball 0 T₀.radius))
    (hRadR : MapsTo eR (ball (0:E) ρ) (ball 0 T₁.radius))
    (g : C(ChordInterval,M)) (hg : ∀ t, g t ∈ ψ.source) :
    ∃ ε > (0:ℝ), ∀ᶠ ℓ in atTop, ∀ (q : C(Sq,M)),
      ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap q) closedStrip →
      (∀ (side : Bool) s, stripMap q (s,(if side then (1 : ℝ) else 0)) ∈ L side) →
      (∀ z ∈ closedStrip ∩ Ω,
        dist (stripMap q z) (g (chordParameter z.2)) < ε ∧
        dist ((spliceAt ℓ) (z,0)) (g (chordParameter z.2)) < ε) →
      ∃ ξ : Point → E, ContDiffOn ℝ ∞ ξ (closedStrip ∩ Ω) ∧
        (∀ z ∈ closedStrip ∩ Ω, ‖ξ z‖ ≤ rad ∧ (spliceAt ℓ) (z,ξ z) = stripMap q z) ∧
        ∀ (side : Bool) s, (s,(if side then (1 : ℝ) else 0)) ∈ Ω → ξ (s,(if side then (1 : ℝ) else 0)) ∈ (P ℓ) side s := by
  let : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Λ := compactChordSplice F₀ F₁ eL eR
  have hL : ContDiffOn ℝ ∞ left closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ Fr₀ hu
  have hR : ContDiffOn ℝ ∞ right closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures i v₀ Fr₁ hv
  have hReadL (z : Point) (v : E) (hv : v ∈ ball (0:E) T₀.radius) :
      F₀ (left z,v) = C₀.S.coordinateTube ψ (z,v) := by
    change F₀ (left z,v) = ψ (C₀.S.tube (z,v))
    rw [← C₀.S.compactTube_pullback,C₀.compactTube_eq]
    exact hRead₀ _ _ hv
  have hReadR (z : Point) (v : E) (hv : v ∈ ball (0:E) T₁.radius) :
      F₁ (right z,v) = C₁.S.coordinateTube ψ (z,v) := by
    change F₁ (right z,v) = ψ (C₁.S.tube (z,v))
    rw [← C₁.S.compactTube_pullback,C₁.compactTube_eq]
    exact hRead₁ _ _ hv
  have hSourceL (z : Point) (v : E) (hV : v ∈ ball (0:E) T₀.radius) (hDom : (left z,v) ∈ U₀) :
      C₀.S.tube (z,v) ∈ ψ.source := by rw [← C₀.S.compactTube_pullback,C₀.compactTube_eq]; exact hSource₀ _ _ hV hDom
  have hSourceR (z : Point) (v : E) (hV : v ∈ ball (0:E) T₁.radius) (hDom : (right z,v) ∈ U₁) :
      C₁.S.tube (z,v) ∈ ψ.source := by rw [← C₁.S.compactTube_pullback,C₁.compactTube_eq]; exact hSource₁ _ _ hV hDom
  obtain ⟨trim,_,hGeom⟩ := exists_retained_neckTube_geometry ψ S T a b N
    hU₀ hU₁ hF₀ hF₁ hL hR T₀.radius_pos T₁.radius_pos hReadL hReadR hSourceL hSourceR hChart
  obtain ⟨trimN,_,hFeatureN⟩ := N.tail_features
  have hForward := retained_neckTube_mem_actual_trace h₀ h₁ k₀ k₁ C₀ C₁ ψ eL eR B N
    hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart hFlat hρN hRadL hRadR
  have H (side : Bool) := N.exists_literal_reverseTrace N.endpoint_jacobian (B side) hρ
  choose V R R' T' _hV hR' _hR'R hRN hRρ _hT' hTrace hTrim using H
  let rad' := min rad (min (R' false) (R' true))
  have hrad' : 0 < rad' := lt_min hrad (lt_min (hR' false) (hR' true))
  have hrside (side : Bool) : rad' ≤ R' side := by
    cases side
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hcParam (t : ChordInterval) : chordParameter (t:ℝ) = t :=
    Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one t.property))
  have hLiteral (ℓ s : ℝ) (t : ChordInterval) (hs : |s| ≤ 2) (hℓ : |s| ≤ ℓ-(trim+2))
      (x : E) (hx : x ∈ ball (0:E) N.radius) :
      let p := (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s)
      Λ (p,x) ∈ ψ.target ∧ (spliceAt ℓ) ((s,t.val),x) = ψ.symm (Λ (p,x)) := by
    have hlen : trim+2 ≤ ℓ := by linarith [abs_nonneg s]
    let z : Point := (s,t.val)
    have hz : z ∈ Icc (-2:ℝ) 2 ×ˢ Icc (0:ℝ) 1 := ⟨abs_le.mp hs,t.property⟩
    obtain ⟨_,_,_,_,hCoord,hTarget,_,hLeft,hRight⟩ := hGeom ℓ 2 hlen
    have he := reverseReadback_directSplice_bufferedIdentity ψ S T eL eR ℓ z x _
      (hCoord z hz x hx) (hTarget z hz x hx).1 (hLeft z hz x hx) (hRight z hz x hx)
    simpa only [z,spatialSpliceMiddleFeature,cobordismFixedBoundary_physicalFeatures,
      Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero,hcParam] using he
  obtain ⟨U,Q,τ,ε,L₀,hU,hτ,hε,hTrim₀,hQ,hRead⟩ :=
    exists_directSplice_middle_readback ψ S T eL eR N N.endpoint_jacobian g hg hLiteral hrad'
  let Large := max (L₀+2) (max (trimN+2) (max (T' false+2) (T' true+2)))
  refine ⟨ε,hε,?_⟩
  filter_upwards [hForward,eventually_ge_atTop Large] with ℓ hSide hℓ q hq hSides hClose
  have hℓ₀ : L₀+2 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hℓG : trim+2 ≤ ℓ := hTrim₀.trans (by linarith only [hℓ₀])
  have hℓN : trimN+2 ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans hℓ)
  have hℓ' (side : Bool) : T' side+2 ≤ ℓ := by
    have h := (le_max_right (trimN+2) (max (T' false+2) (T' true+2))).trans ((le_max_right _ _).trans hℓ)
    cases side
    · exact (le_max_left _ _).trans h
    · exact (le_max_right _ _).trans h
  obtain ⟨hCentre,_,_,hFrame,hCoord,hTarget,_,hLeft,hRight⟩ := hGeom ℓ 2 hℓG
  have hPlane := cylindricalSplice_growingTrace_eq_common_comap h₀ h₁ k₀ k₁ C₀ C₁
    ψ eL eR B ℓ 2 hFlat hCentre
  let d (z : Point) := ψ (stripMap q z) - Λ ((ζ ℓ) z,0)
  let ξ (z : Point) := Q ((ζ ℓ) z,d z)
  have hzB (z : Point) (hz : z ∈ closedStrip ∩ Ω) :
      z ∈ Icc (-2:ℝ) 2 ×ˢ Icc (0:ℝ) 1 :=
    ⟨abs_le.mp (show |z.1| ≤ 2 from (show |z.1| < 2 from hz.2).le),hz.1⟩
  have hfz (z : Point) (hz : z ∈ closedStrip ∩ Ω) : (ζ ℓ) z ∈ N.features := by
    rcases z with ⟨s,t⟩
    simpa only [spatialSpliceMiddleFeature,cobordismFixedBoundary_physicalFeatures,
      Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero] using hFeatureN ℓ s (chordParameter t)
      (by linarith only [hℓN,(abs_le.mpr (hzB (s,t) hz).1 : |s| ≤ 2)])
  have hReader (z : Point) (hz : z ∈ closedStrip ∩ Ω) :
      (ζ ℓ) z ∈ U ∧ d z ∈ ball (0:E) τ ∧ stripMap q z ∈ ψ.source ∧
      ξ z ∈ ball (0:E) (min N.radius rad') ∧ (spliceAt ℓ) (z,ξ z) = stripMap q z := by
    let t := chordParameter z.2
    have ht : t.val = z.2 := congrArg Subtype.val (projIcc_of_mem zero_le_one hz.1)
    have hz' : (z.1,t.val) = z := Prod.ext rfl ht
    have hs : |z.1| ≤ 2 := abs_le.mpr (hzB z hz).1
    have hh := hRead ℓ z.1 t (stripMap q z) hs (by linarith only [hs,hℓ₀])
    have h0 := reverseReadback_directSplice_bufferedIdentity ψ S T eL eR ℓ z 0 _
      (hCoord z (hzB z hz) 0 (mem_ball_self N.radius_pos))
      (hTarget z (hzB z hz) 0 (mem_ball_self N.radius_pos)).1
      (hLeft z (hzB z hz) 0 (mem_ball_self N.radius_pos))
      (hRight z (hzB z hz) 0 (mem_ball_self N.radius_pos))
    have h0' : ψ ((spliceAt ℓ) (z,0)) = Λ ((ζ ℓ) z,0) := by
      rw [h0.2]
      exact ψ.toOpenPartialHomeomorph.right_inv h0.1
    rw [hz'] at hh
    simpa only [ξ,d,h0',spatialSpliceMiddleFeature,cobordismFixedBoundary_physicalFeatures,
      Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,add_zero,sub_zero] using
      hh (hClose z hz).1 (hClose z hz).2
  have hFeat : ContDiffOn ℝ ∞ (ζ ℓ) (closedStrip ∩ Ω) :=
    (contDiffOn_spatialSpliceMiddleFeature left right ℓ hL hR).mono inter_subset_left
  have hPhysical : ContDiffOn ℝ ∞ (ψ ∘ stripMap q) (closedStrip ∩ Ω) :=
    (ψ.contMDiffOn.comp (hq.mono inter_subset_left) (fun z hz ↦ (hReader z hz).2.2.1)).contDiffOn
  have hΛ₀ : ContDiffOn ℝ ∞ (fun z : Point ↦ Λ ((ζ ℓ) z,0)) (closedStrip ∩ Ω) :=
    N.smooth.comp (hFeat.prodMk contDiffOn_const)
      (fun z hz ↦ ⟨hfz z hz,mem_ball_self N.radius_pos⟩)
  have hd : ContDiffOn ℝ ∞ d (closedStrip ∩ Ω) := hPhysical.sub hΛ₀
  refine ⟨ξ, hQ.comp (hFeat.prodMk hd) (fun z hz ↦ ⟨(hReader z hz).1,(hReader z hz).2.1⟩),?_,?_⟩
  · intro z hz
    obtain ⟨hx,hEq⟩ := (hReader z hz).2.2.2
    exact ⟨(mem_ball_zero_iff.mp hx).le.trans ((min_le_right _ _).trans (min_le_left _ _)),hEq⟩
  · intro side s hs
    let z : Point := (s,(if side then (1 : ℝ) else 0))
    have hz : z ∈ closedStrip ∩ Ω :=
      ⟨by cases side <;> norm_num [z,closedStrip],hs⟩
    have hs' : |s| ≤ 2 := abs_le.mpr (hzB z hz).1
    have hP := hPlane side s hs'
    have hG := hFrame z (hzB z hz)
    have hJInv := (N.displaced ((ζ ℓ) z) (hfz z hz) 0 (mem_ball_self N.radius_pos)).2.2.2.2.2
    obtain ⟨J,hJ⟩ := hJInv
    have hJΓ : J.toContinuousLinearMap = (Γ ℓ) z := hJ.trans hG.symm
    have hFwd (v : E) (hv : v ∈ ball (0:E) (R side)) (hV : J v ∈ B side) :
        Λ ((ζ ℓ) z,v) ∈ B side := by
      have hvN := ball_subset_ball (hRN side) hv
      have hp : v ∈ (P ℓ) side s := by
        rw [hP]
        change (Γ ℓ) z v ∈ B side
        rwa [← hJΓ]
      have htube := hSide side s v (ball_subset_ball (hRρ side) hv) hp
      have hExact := reverseReadback_directSplice_bufferedIdentity ψ S T eL eR ℓ z v _
        (hCoord z (hzB z hz) v hvN) (hTarget z (hzB z hz) v hvN).1
        (hLeft z (hzB z hz) v hvN) (hRight z (hzB z hz) v hvN)
      rw [hExact.2] at htube
      exact ((hFlat side).symm_apply_mem_iff hExact.1).1 htube
    have hReadz := hReader z hz
    have hActual := (hReadz.2.2.2).2
    have hv₀ := (hReadz.2.2.2).1
    have hvN := ball_subset_ball (min_le_left _ _) hv₀
    have hExact := reverseReadback_directSplice_bufferedIdentity ψ S T eL eR ℓ z (ξ z) _
      (hCoord z (hzB z hz) (ξ z) hvN) (hTarget z (hzB z hz) (ξ z) hvN).1
      (hLeft z (hzB z hz) (ξ z) hvN) (hRight z (hzB z hz) (ξ z) hvN)
    have hFlatValue : Λ ((ζ ℓ) z,ξ z) ∈ B side := by
      apply ((hFlat side).symm_apply_mem_iff hExact.1).1
      change ψ.symm (Λ ((ζ ℓ) z,ξ z)) ∈ L side
      have heq : ψ.symm (Λ ((ζ ℓ) z,ξ z)) = stripMap q z :=
        hExact.2.symm.trans hActual
      rw [heq]
      exact hSides side s
    have hFeatSide : (ζ ℓ) z ∈ V side := by
      have ht := hTrim side ℓ s (chordParameter z.2) (by linarith only [hs',hℓ' side])
      simpa only [z,spatialSpliceMiddleFeature,cobordismFixedBoundary_physicalFeatures,
        Prod.mk_add_mk,Prod.mk_sub_mk,add_zero,sub_zero] using ht
    have hOut := hTrace side ((ζ ℓ) z) hFeatSide J hJ hFwd (ξ z)
      (ball_subset_ball ((min_le_right _ _).trans (hrside side)) hv₀) hFlatValue
    rw [hP,← hJΓ]
    exact hOut


/-- Reverse Step 2 on the exact selected datum: the same retained
completed tube, two original component sections, finite neck ball,
branes, length and δ. The only analytic inputs about the candidate are
physical closeness and its genuine faster-decaying two exterior ends.
The conclusion is regional membership, not weighted-smallness,
phase-centering or nonlinear uniqueness. -/
theorem exists_selected_reverseReadback_regionalState
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    {F₀ F₁ : Feat × E → E} {U₀ U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hRead₀ : ∀ q x, x ∈ ball (0:E) T₀.radius → F₀ (a q,x) = ψ (T₀.tube (q,x)))
    (hRead₁ : ∀ q x, x ∈ ball (0:E) T₁.radius → F₁ (b q,x) = ψ (T₁.tube (q,x)))
    (hSource₀ : ∀ q x, x ∈ ball (0:E) T₀.radius → (a q,x) ∈ U₀ → T₀.tube (q,x) ∈ ψ.source)
    (hSource₁ : ∀ q x, x ∈ ball (0:E) T₁.radius → (b q,x) ∈ U₁ → T₁.tube (q,x) ∈ ψ.source)
    (hChart : ball (0:E) rChart ⊆ ψ.target)
    (hFlat : ∀ side, ψ.toOpenPartialHomeomorph.IsImage (L side) (B side))
    {ρ rad κ : ℝ} (hρ : 0 < ρ) (hrad : 0 < rad) (hradρ : rad < ρ)
    (hρN : ρ ≤ N.radius) (hκ : 0 < κ) (hδκ : δ < κ)
    (hRadL : MapsTo eL (ball (0:E) ρ) (ball 0 T₀.radius))
    (hRadR : MapsTo eR (ball (0:E) ρ) (ball 0 T₁.radius))
    (g : C(ChordInterval,M)) (hg : ∀ t, g t ∈ ψ.source)
    (pL pR : M)
    (huEnd : CobordismFixedBoundaryEndReadoutJets I (stripMap u₀) pL true κ)
    (hvEnd : CobordismFixedBoundaryEndReadoutJets I (stripMap v₀) pR false κ) :
    ∃ ε > (0:ℝ), ∀ᶠ ℓ in atTop,
      ∀ (U : SpatialStripTube I (M := M) δ (P ℓ)), U.radius = ρ → U.tube = (spliceAt ℓ) →
      ∀ (q : C(Sq,M)), ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap q) closedStrip →
      (∀ (side : Bool) s, stripMap q (s,(if side then (1 : ℝ) else 0)) ∈ L side) →
      CobordismFixedBoundaryEndReadoutJets I (stripMap q) pL true κ →
      CobordismFixedBoundaryEndReadoutJets I (stripMap q) pR false κ →
      (∀ z ∈ closedStrip ∩ reverseReadbackPiece (some false),
        dist (stripMap q z) (stripMap u₀ (z+(ℓ,0))) < ε) →
      (∀ z ∈ closedStrip ∩ reverseReadbackPiece (some true),
        dist (stripMap q z) (stripMap v₀ (z-(ℓ,0))) < ε) →
      (∀ z ∈ closedStrip ∩ Ω,
        dist (stripMap q z) (g (chordParameter z.2)) < ε ∧
        dist ((spliceAt ℓ) (z,0)) (g (chordParameter z.2)) < ε) →
      ∃ (x : StripW1p δ (P ℓ) 4), x ∈ U.region ∧ U.map x = q ∧
        ∀ z ∈ closedStrip, ‖U.fullBoundedValue x z‖ ≤ rad := by
  let ΩL := reverseReadbackPiece (some false)
  let ΩR := reverseReadbackPiece (some true)
  have hΩL : IsOpen ΩL := isOpen_lt continuous_fst continuous_const
  have hΩR : IsOpen ΩR := isOpen_lt continuous_const continuous_fst
  obtain ⟨εL,hεL,hReadL⟩ := exists_selected_reverseExteriorPiece h₀ h₁ C₀ hu eL hrad
  obtain ⟨εR,hεR,hReadR⟩ := exists_selected_reverseExteriorPiece k₀ k₁ C₁ hv eR hrad
  obtain ⟨εM,hεM,hReadM⟩ := exists_selected_reverseMiddlePiece h₀ h₁ k₀ k₁ C₀ C₁ ψ eL eR B hu hv
    N hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart hFlat hρ hrad hρN hRadL hRadR g hg
  let ε := min εM (min εL εR)
  have hε₀ : ε ≤ εL := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁ : ε ≤ εR := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε,lt_min hεM (lt_min hεL hεR),?_⟩
  filter_upwards [hReadM] with ℓ hMiddle U hRadius hTube q hq hSides hqL hqR hCloseL hCloseR hCloseM
  have hShiftR (z : Point) : z+(-ℓ,0) = z-(ℓ,0) := by
    rw [sub_eq_add_neg,Prod.neg_mk,neg_zero]
  obtain ⟨ξL,hSmoothL,hExactL,hTraceL,hDecayL⟩ := hReadL ℓ q hq ΩL hΩL
    (fun z hz ↦ (hCloseL z hz).trans_le hε₀) hSides
  obtain ⟨ξR,hSmoothR,hExactR,hTraceR,hDecayR⟩ := hReadR (-ℓ) q hq ΩR hΩR
    (fun z hz ↦ by rw [hShiftR]; exact (hCloseR z hz).trans_le hε₁) hSides
  obtain ⟨ξM,hSmoothM,hExactM,hTraceM⟩ := hMiddle q hq hSides (fun z hz ↦
    ⟨(hCloseM z hz).1.trans_le (min_le_left _ _),(hCloseM z hz).2.trans_le (min_le_left _ _)⟩)
  obtain ⟨DL,hDL,hTailL⟩ := hDecayL true pL κ hκ hqL huEnd
  obtain ⟨DR,hDR,hTailR⟩ := hDecayR false pR κ hκ hqR hvEnd
  obtain ⟨rL,hrL⟩ := eventually_atBot.mp hTailL
  obtain ⟨rR,hrR⟩ := eventually_atTop.mp hTailR
  let ξpiece : Option Bool → Point → E
    | none => ξM
    | some false => ξL
    | some true => ξR
  have hSmooth (j : Option Bool) :
      ContDiffOn ℝ ∞ (ξpiece j) (closedStrip ∩ reverseReadbackPiece j) := by
    rcases j with _|j
    · exact hSmoothM
    · cases j
      · exact hSmoothL
      · exact hSmoothR
  have hSmall (j : Option Bool) (z : Point) (hz : z ∈ closedStrip ∩ reverseReadbackPiece j) :
      ‖ξpiece j z‖ ≤ rad := by
    rcases j with _|j
    · exact (hExactM z hz).1
    · cases j
      · exact (hExactL z hz).1
      · exact (hExactR z hz).1
  have hExact (j : Option Bool) (z : Point) (hz : z ∈ closedStrip ∩ reverseReadbackPiece j) :
      U.tube (z,ξpiece j z) = stripMap q z := by
    rw [hTube]
    rcases j with _|j
    · exact (hExactM z hz).2
    · cases j
      · have hzL : z.1 < -1 := hz.2
        rw [DirectSplice.tube_left ψ S T eL eR ℓ _ hzL.le]
        exact (hExactL z hz).2
      · have hzR : (1:ℝ) < z.1 := hz.2
        rw [DirectSplice.tube_right ψ S T eL eR ℓ _ hzR.le,← hShiftR]
        exact (hExactR z hz).2
  have hTrace (j : Option Bool) (side : Bool) (s : ℝ) (hs : (s,(if side then (1 : ℝ) else 0)) ∈ reverseReadbackPiece j) :
      ξpiece j (s,(if side then (1 : ℝ) else 0)) ∈ (P ℓ) side s := by
    rcases j with _|j
    · exact hTraceM side s hs
    · cases j
      · have hsL : s < -1 := hs
        simp only [DirectSplice.tracePlanes,ite_eq_left hsL.le]
        exact hTraceL side s hs
      · have hsR : (1:ℝ) < s := hs
        have hNot : ¬ s ≤ -1 := by linarith
        simp only [DirectSplice.tracePlanes,ite_eq_right hNot,ite_eq_left hsR.le]
        change eR (ξR (s,(if side then (1 : ℝ) else 0))) ∈
          cobordismFixedBoundaryTracePlanes j₀ j₁ v₀ Fr₁.frame k₀ k₁ side (s-ℓ)
        rw [sub_eq_add_neg]
        exact hTraceR side s hs
  have hA (z : Point) (hz : z ∈ closedStrip) (hs : z.1 ≤ -(-rL))
      (ho : z ∈ reverseReadbackPiece (some false)) :
      ‖reverseReadbackJet (ξpiece (some false)) z‖ ≤ DL * Real.exp (-(κ * |z.1|)) := by
    have hs' : z.1 ≤ rL := by simpa only [neg_neg] using hs
    exact hrL z.1 hs' z.2 ⟨hz,ho⟩
  have hD (z : Point) (hz : z ∈ closedStrip) (hs : rR ≤ z.1)
      (ho : z ∈ reverseReadbackPiece (some true)) :
      ‖reverseReadbackJet (ξpiece (some true)) z‖ ≤ DR * Real.exp (-(κ * |z.1|)) :=
    hrR z.1 hs z.2 ⟨hz,ho⟩
  obtain ⟨ξ,_,hξ,x,hx,hMap,_,hVal⟩ := exists_regionalState_of_literal_reverseReadbackPieces U q
    ξpiece hrad.le (by rw [hRadius]; exact hradρ) hSmooth hSmall hExact
    (fun j s hs ↦ hTrace j false s hs) (fun j s hs ↦ hTrace j true s hs)
    hδκ hδκ hDL.le hDR.le hA hD
  exact ⟨x,hx,hMap,fun z hz ↦ by rw [hVal z hz]; exact hξ z hz⟩

end SelectedMiddle

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_reverseMiddlePiece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_reverseMiddlePiece

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_reverseReadback_regionalState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_reverseReadback_regionalState

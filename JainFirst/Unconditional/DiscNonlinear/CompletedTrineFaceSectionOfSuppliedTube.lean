module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceSuppliedOffsetDirect
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceSuppliedCoefficients
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceTube
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceSuppliedRetainedSection

/-! Construct the literal completed local-S C¹ section on a supplied
native tube with the already chosen coefficient domain. The retained
record's tube is exactly the supplied S, not a second realization with
a smaller radius or different native frame. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface NativeInterface.V2 Pairwise.TrineAmbient
open NativeDiscFacePreglue Pairwise.NativeBaseStage Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "E₃" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace E₃ := FiniteDimensional.proper ℝ E₃

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (NativeDiscFacePreglue.sideBrane globalTrine globalEquators upper) → ℤ}

variable (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
local notation "f" => preglue b node hε
local notation "A" => F.data a
local notation "Gₚ" => trineSpatialResidualPrincipal f A
local notation "Fₚ" => trineSpatialResidualZeroth f A

variable {b node hε} {δ : ℝ}

variable (b node hε) in
/-- The exact completed section on the supplied native S. A heterogeneous
equality only accounts for the section record's dependent plane type;
there is no change of tube, point map, representative, weight, or frame. -/
theorem exists_retained_native_trine_disc_section_of_supplied_tube
    {hεL : 0 < εL} {hπ : εL < Real.pi} {rate : ℝ}
    (hPacket : OriginalLocalPacket εL hεL hπ rate δ F a)
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes f T (preglue_edges b node hε)))
    (hTube : S.compactTube = trineSpatialCompactTube f T)
    (hMap : S.map 0 = f)
    (hEnds : ∀ d t, S.map d (chordStart,t) = x.val t ∧ S.map d (chordFinish,t) = x.val t)
    (hTrace : ∀ d ∈ S.region, ∀ (side : Bool) (s : ℝ)
      (v : TangentSpace I₃ (stripMap (S.map d) (s,if side then 1 else 0))),
      S.frame d (s,if side then 1 else 0) v ∈ trineSpatialPlanes f T (preglue_edges b node hε) side s ↔
        (trineArcBrane side).TangentAt (stripMap (S.map d) (s,if side then 1 else 0)) v)
    (hFrame : ∃ C > (0 : ℝ), ∀ d ∈ S.region, ∀ w ∈ closedStrip,
      ∀ v : TangentSpace I₃ (stripMap (S.map d) w),
        ‖S.frame d w v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap (S.map d) w) v‖ ∧
        ‖tangentSpaceCastModel I₃ (stripMap (S.map d) w) v‖ ≤ C * ‖S.frame d w v‖)
    (U₀ : Set TrineSpatialFeatures) (hU₀ : IsOpen U₀)
    (hRange : range (trineSpatialFeatures f T) ⊆ U₀)
    (hProduct : U₀ ×ˢ ball (0:E₃) S.radius ⊆ trineSpatialResidualDomain f) :
    ∃ Q : RetainedNativeDiscSection A x (trineArcBrane false) (trineArcBrane true) f δ,
      Q.chart.planes = trineSpatialPlanes f T (preglue_edges b node hε) ∧ HEq Q.tube S ∧
        Q.tube.radius = S.radius ∧ Q.tube.compactTube = S.compactTube := by
  have hδ : 0 < δ := (originalEnd (x := x) hPacket).1

  obtain ⟨background,hB,hG,hF,hCoe⟩ :=
    exists_trine_supplied_face_coefficients b node hε hεL hπ T S hTube U₀ hRange hProduct
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  obtain ⟨e,he⟩ := exists_trine_supplied_face_weighted_offset b node hε T S hMap
    background U hB hF (fun z hz ↦ (hCoe z hz 0 (mem_ball_self S.radius_pos)).2)

  have hNative (d : StripW1p δ (trineSpatialPlanes f T (preglue_edges b node hε)) 4)
      (hd : d ∈ S.region) (side : Bool) (s : ℝ) :
      stripMap (S.map d) (s,if side then 1 else 0) ∈ (trineArcBrane side).support := by
    let w : Point := (s, if side then 1 else 0)
    have hw : w ∈ closedStrip := by cases side <;> simp [w, closedStrip]
    have hp := S.value_mem_movingPlane_of_region hδ.le hd side s hw
    change stripMap (S.map d) w ∈ _
    rw [S.stripMap_eq_tube hd hw]
    have ht : chordParameter (if side then (1 : ℝ) else 0) =
        if side then chordFinish else chordStart := by
      cases side <;> apply Subtype.ext <;> norm_num [projIcc]
    rw [← S.compactTube_pullback, hTube]
    dsimp only [w]
    rw [ht, trineArcBrane_support]
    exact trineSpatialCompactTube_boundary f T (preglue_edges b node hε) side s _ hp
  refine exists_retained_native_disc_section_of_supplied_physical_data A x
    (trineArcBrane false) (trineArcBrane true) (trineArcBrane_support false)
    (trineArcBrane_support true) hδ f S hMap hEnds ?_ ?_ ?_ hFrame
    background U hU Gₚ Fₚ hG hF hB hCoe e he
  · intro d hd side s
    cases side
    · exact hNative d hd false s
    · exact hNative d hd true s
  · intro d hd s v
    exact hTrace d (S.core_subset_region hd) false s v
  · intro d hd s v
    exact hTrace d (S.core_subset_region hd) true s v

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_retained_native_trine_disc_section_of_supplied_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_retained_native_trine_disc_section_of_supplied_tube

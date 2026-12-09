module

public import JainFirst.Pairwise.TrineSpatialGluingTraceProjectionTranslated
public import JainFirst.Floer.StripEndTopology
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame

/-!
# Bounded first derivatives of the actual boundary projections

The fixed Hilbert readout has no longitudinal variation. The actual
projection estimates therefore give smooth native projector fields and
vanishing first derivatives at both ends. Their derivatives extend
continuously to the compactified strip and have a common global bound.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Fibre" => TrineArcFibre
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "tail" out:max => (ite (out = true) (atBot : Filter ℝ) atTop)
attribute [local instance] complexEuclideanRealInnerProduct

theorem trineSpatialGluingTraceProjectionHilbert_eq_normalized
    (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (e : Fibre ≃L[ℝ] H)
    (hEdge : ∀ (j : Bool) (t : I), f (t, edge j) ∈ (trineArcBrane j).support)
    (j : Bool) (t : I) :
    trineSpatialGluingTraceProjectionHilbert f T e hEdge j t =
      (trineSpatialIndexNormalizedCompactTrace f T
        (trineSpatialIndexNativeNormalizedFrame f T (fun _ ↦ e)) hEdge j t).starProjection := by
  change ((trineSpatialIndexCompactTracePlane f T hEdge j t).map e.toLinearMap).starProjection =
    ((trineSpatialIndexCompactTracePlane f T hEdge j t).map
      (trineMaslovSpatialReadout f T
        (trineSpatialIndexNativeNormalizedFrame f T (fun _ ↦ e)) (t, edge j)).toLinearMap).starProjection
  rw [trineMaslovSpatialReadout_nativeNormalizedFrame]

/-- Conjugation is a bounded linear map between the two operator spaces. -/
def trineSpatialGluingTraceProjectionConjugate (e : Fibre ≃L[ℝ] H) :
    (H →L[ℝ] H) →L[ℝ] (Fibre →L[ℝ] Fibre) :=
  ((ContinuousLinearMap.compL ℝ Fibre H Fibre) e.symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ Fibre H H).flip e.toContinuousLinearMap)

theorem trineSpatialGluingTraceProjectionConjugate_apply (e : Fibre ≃L[ℝ] H)
    (A : H →L[ℝ] H) :
    trineSpatialGluingTraceProjectionConjugate e A =
      e.symm.toContinuousLinearMap.comp (A.comp e.toContinuousLinearMap) := rfl

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))

private theorem trineSpatialGluingTraceProjection_fixed_readout_smooth (e : Fibre ≃L[ℝ] H) :
    ContDiffOn ℝ ∞ (trineSpatialIndexCylindricalReadout u.map T
      (trineSpatialIndexNativeNormalizedFrame u.map T (fun _ ↦ e))) Floer.closedStrip := by
  have hEq : trineSpatialIndexCylindricalReadout u.map T
      (trineSpatialIndexNativeNormalizedFrame u.map T (fun _ ↦ e)) =
      fun _ ↦ e.toContinuousLinearMap := by
    funext z
    change (trineMaslovSpatialReadout u.map T
      (trineSpatialIndexNativeNormalizedFrame u.map T (fun _ ↦ e))
        (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap = _
    rw [trineMaslovSpatialReadout_nativeNormalizedFrame]
  rw [hEq]
  exact contDiffOn_const

theorem contDiff_trineSpatialGluingTraceProjectionHilbert (e : Fibre ≃L[ℝ] H) (j : Bool) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ trineSpatialGluingTraceProjectionHilbert u.map T e
      (trineMaslovStripSupport u) j (stripParameter s)) := by
  have h := contDiff_trineSpatialIndexNormalizedTraceProjection u.map T
    (trineSpatialIndexNativeNormalizedFrame u.map T (fun _ ↦ e)) (trineMaslovStripSupport u)
    trineSpatialBoundaryVelocity trineSpatialTangentAt_exists_boundaryAxes
    u.smooth contDiff_trineSpatialBoundaryVelocity
    (trineSpatialGluingTraceProjection_fixed_readout_smooth u T e) j
  refine contDiffOn_univ.mp (h.contDiffOn.congr fun s _ ↦ ?_)
  exact (trineSpatialGluingTraceProjectionHilbert_eq_normalized u.map T e
    (trineMaslovStripSupport u) j (stripParameter s))

/-- The native projection is genuinely smooth in the real longitudinal
coordinate, including every finite point of the two boundary lines. -/
theorem contDiff_trineSpatialGluingTraceProjection (j : Bool) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ trineSpatialGluingTraceProjection u T j (stripParameter s)) := by
  exact (trineSpatialGluingTraceProjectionConjugate
    (trineSpatialReferenceCoordinates u.map T D)).contDiff.comp
      (contDiff_trineSpatialGluingTraceProjectionHilbert u T
        (trineSpatialReferenceCoordinates u.map T D) j)

variable
  (hCert : ∀ i, SphereStripCertifiedTails
    (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
  {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
  (a : Bool → TrineProduct)
  (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)

include hCert hγ hDecay ha in
private theorem trineSpatialGluingTraceProjectionHilbert_deriv_tail
    (e : Fibre ≃L[ℝ] H) (j out : Bool) :
    Tendsto (fun s : ℝ ↦ deriv (fun r : ℝ ↦ trineSpatialGluingTraceProjectionHilbert
      u.map T e (trineMaslovStripSupport u) j (stripParameter r)) s)
      (tail out) (𝓝 0) := by
  let A := trineSpatialIndexNativeNormalizedFrame u.map T (fun _ ↦ e)
  let p (s : ℝ) := trineSpatialGluingTraceProjectionHilbert u.map T e
    (trineMaslovStripSupport u) j (stripParameter s)
  have hE : ∀ (o b : Bool), ∀ᶠ s in tail o,
      trineMaslovSpatialReadout u.map T A (stripParameter s, edge b) =
        trineMaslovSpatialReadout u.map T A (side o, edge b) := by
    intro o b
    exact Filter.Eventually.of_forall fun s ↦ by
      simp only [A, trineMaslovSpatialReadout_nativeNormalizedFrame]
  obtain ⟨_, hTail⟩ := trineSpatial_actualNormalizedProjectionData u T A hCert hγ hDecay a ha
    (trineSpatialGluingTraceProjection_fixed_readout_smooth u T e) hE
  obtain ⟨C, _, hC⟩ := hTail j (!out)
  have hFilter : (if (!out) = true then (atTop : Filter ℝ) else atBot) = tail out := by
    cases out <;> rfl
  rw [hFilter] at hC
  have hP : (fun s : ℝ ↦ (trineMaslovNormalizedPlanes u.map T A
      (trineMaslovStripSupport u) j s).starProjection) = p := by
    funext s
    exact (trineSpatialGluingTraceProjectionHilbert_eq_normalized u.map T e
      (trineMaslovStripSupport u) j (stripParameter s)).symm
  have hBound : ∀ᶠ s in tail out, ‖deriv p s‖ ≤ C * Real.exp (-γ * |s|) := by
    filter_upwards [hC] with s hs
    rw [hP] at hs
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hs
  have hAbs : Tendsto (fun s : ℝ ↦ |s|) (tail out) atTop := by
    cases out
    · exact tendsto_abs_atTop_atTop
    · exact tendsto_abs_atBot_atTop
  have hExp : Tendsto (fun s : ℝ ↦ C * Real.exp (-γ * |s|)) (tail out) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp
      (hAbs.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul C
  exact squeeze_zero_norm' hBound hExp

include hCert hγ hDecay ha in
/-- The true longitudinal derivative of the native projector extends
continuously over both compactified ends, with value zero there. -/
theorem exists_trineSpatialGluingTraceProjectionDerivCompactification (j : Bool) :
    ∃ K : C(Square, Fibre →L[ℝ] Fibre),
      (∀ s : ℝ, ∀ t : ChordInterval,
        K (stripParameter s, t) =
          deriv (fun r : ℝ ↦ trineSpatialGluingTraceProjection u T j (stripParameter r)) s) ∧
      (∀ t, K (chordStart, t) = 0) ∧ (∀ t, K (chordFinish, t) = 0) := by
  let e := trineSpatialReferenceCoordinates u.map T D
  let p (s : ℝ) := trineSpatialGluingTraceProjectionHilbert u.map T e
    (trineMaslovStripSupport u) j (stripParameter s)
  let c := trineSpatialGluingTraceProjectionConjugate e
  have hp : ContDiff ℝ ∞ p := contDiff_trineSpatialGluingTraceProjectionHilbert u T e j
  have hcp : Continuous (deriv p) := hp.continuous_deriv (by simp)
  have hLim (out : Bool) : TendstoUniformlyOn (fun s (_ : ℝ) ↦ deriv p s)
      (fun _ ↦ (0 : H →L[ℝ] H)) (tail out) (Icc (0 : ℝ) 1) := by
    have h := trineSpatialGluingTraceProjectionHilbert_deriv_tail u T hCert hγ hDecay a ha e j out
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [h.eventually (Metric.ball_mem_nhds (0 : H →L[ℝ] H) hε)] with s hs t _
    simpa only [Metric.mem_ball, dist_comm] using hs
  obtain ⟨K, hK, hK₀, hK₁⟩ := exists_compactifiedStripMap
    (hcp.comp continuous_fst).continuousOn (hLim true) (hLim false)
  refine ⟨⟨fun z ↦ c (K z), c.continuous.comp K.continuous⟩, ?_, ?_, ?_⟩
  · intro s t
    change c (K (stripParameter s, t)) = _
    rw [hK]
    exact (c.hasFDerivAt.comp_hasDerivAt s ((hp.differentiable (by simp) s).hasDerivAt)).deriv.symm
  · intro t
    change c (K (chordStart, t)) = 0
    rw [hK₀, map_zero]
  · intro t
    change c (K (chordFinish, t)) = 0
    rw [hK₁, map_zero]

include hCert hγ hDecay ha in
/-- One finite bound controls the actual longitudinal derivatives on
both boundary lines and at every finite strip parameter. -/
theorem exists_trineSpatialGluingTraceProjection_deriv_bound :
    ∃ K ≥ (0 : ℝ), ∀ (j : Bool) (s : ℝ),
      ‖deriv (fun r : ℝ ↦ trineSpatialGluingTraceProjection u T j (stripParameter r)) s‖ ≤ K := by
  obtain ⟨K₀, hK₀, _, _⟩ := exists_trineSpatialGluingTraceProjectionDerivCompactification
    u T hCert hγ hDecay a ha false
  obtain ⟨K₁, hK₁, _, _⟩ := exists_trineSpatialGluingTraceProjectionDerivCompactification
    u T hCert hγ hDecay a ha true
  obtain ⟨M₀, hM₀, hB₀⟩ := (isCompact_range K₀.continuous).isBounded.exists_pos_norm_le
  obtain ⟨M₁, _, hB₁⟩ := (isCompact_range K₁.continuous).isBounded.exists_pos_norm_le
  refine ⟨max M₀ M₁, hM₀.le.trans (le_max_left _ _), ?_⟩
  intro j s
  cases j
  · rw [← hK₀ s chordStart]
    exact (hB₀ _ (mem_range_self (stripParameter s, chordStart))).trans (le_max_left _ _)
  · rw [← hK₁ s chordStart]
    exact (hB₁ _ (mem_range_self (stripParameter s, chordStart))).trans (le_max_right _ _)

end JainFirst.Pairwise.TrineAmbient

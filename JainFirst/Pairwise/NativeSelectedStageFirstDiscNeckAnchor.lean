module

public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGauge
public import JainFirst.HigherConvergenceBasic
import all JainFirst.Floer.StripCore
import all JainFirst.StripBubble2Native
import all JainFirst.StripCompactnessRescaling

/-! # The unchanged principal chord anchors the neck

This applies the previously proved geometric neck engine to the same actual
ordinary-stage critical source, original branes and physical first-disc witness.
No target containment, neck estimate or marked-node identity is supplied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "hω" => (sphereProductForm_isSymplectic (Dart E))
local notation "I₃" => sphereProductModel (Dart E)

variable {D : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}
  {u : ℕ → Strip D input output} (P : CriticalBoundaryProfile G u)

omit [Fintype V] [DecidableEq E] in
/-- The original selected exterior convergence supplies the outer real
anchor in the homogeneous frame, at every fixed positive radius. -/
theorem homogeneousSource_outer_anchor_tendsto {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ (P.homogeneousSource (w.sub n)).complexMap
      (boundaryAffine upper (w.center n).re 1 (b : ℂ)))
      atTop (𝓝 (input.val chordStart)) := by
  let t : ChordInterval := if upper then chordFinish else chordStart
  let x := boundaryAffine upper P.point.re 1 (b : ℂ)
  let g (n : ℕ) := boundaryAffine upper (w.center n).re 1 (b : ℂ)
  have htime (s : ℝ) : (boundaryAffine upper s 1 (b : ℂ)).im = (t : ℝ) := by
    cases upper <;> simp [boundaryAffine, t, chordStart, chordFinish]
  have hmem (s : ℝ) : boundaryAffine upper s 1 (b : ℂ) ∈ complexStrip := by
    change (boundaryAffine upper s 1 (b : ℂ)).im ∈ Icc (0 : ℝ) 1
    rw [htime]
    exact t.property
  have hxne : x ≠ P.point := by
    intro heq
    have h := congrArg Complex.re heq
    cases upper <;> simp [x, boundaryAffine] at h <;> linarith
  have hx : x ∈ complexStrip \ {P.point} := ⟨hmem P.point.re, hxne⟩
  have hc : Tendsto (fun n ↦ ((w.center n).re : ℂ)) atTop (𝓝 (P.point.re : ℂ)) :=
    (Complex.continuous_ofReal.tendsto P.point.re).comp
      ((Complex.continuous_re.tendsto P.point).comp w.center_tendsto)
  have hg : Tendsto g atTop (𝓝 x) := by
    cases upper
    · simpa only [g, x, boundaryAffine, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one] using
        hc.add_const ((1 : ℂ) * (b : ℂ))
    · simpa only [g, x, boundaryAffine, ↓reduceIte, Complex.ofReal_one] using
        (hc.add_const Complex.I).sub_const ((1 : ℂ) * (b : ℂ))
  have hgS : Tendsto g atTop (𝓝[complexStrip \ {P.point}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hg, (hg.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds hxne)).mono fun n hn ↦
        ⟨hmem (w.center n).re, hn⟩⟩
  have hconv := nativeProfileLocallyUniformOn_subsequence P.shiftedSource_local_convergence
    w.strictMono.tendsto_atTop
  have hjoint := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx hconv
    ((P.principalStrip.complexMap_smooth.continuousOn.mono sdiff_subset) x hx)
  have heval := hjoint.comp (tendsto_id.prodMk hgS)
  have hxvalue : P.principalStrip.complexMap x = input.val t := by
    change P.principalStrip.map (stripParameter x.re, chordParameter x.im) = input.val t
    rw [P.principalStrip_stationary]
    change input.val (chordParameter x.im) = input.val t
    rw [show x.im = (t : ℝ) from htime P.point.re,
      show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  rw [hxvalue] at heval
  let F : (Dart E → UnitSphere) → (Dart E → UnitSphere) := chordFlow D t 0
  have hF : Continuous F := (chordFlow_contMDiff D (sphereProductForm_isSymplectic (Dart E)).isNondegenerate).continuous.comp
    ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  have hvalue : F (input.val t) = input.val chordStart := by
    change chordFlow D t 0 (input.val t) = input.val chordStart
    rw [← chord_eq_flow D (sphereProductForm_isSymplectic (Dart E)).isNondegenerate input t,
      chordFlow_trans D (sphereProductForm_isSymplectic (Dart E)).isNondegenerate, chordFlow_self]
  have hlim := (hF.tendsto (input.val t)).comp heval
  rw [hvalue] at hlim
  have hread (n : ℕ) : (P.homogeneousSource (w.sub n)).complexMap (g n) =
      F ((P.shiftedSource (w.sub n)).complexMap (g n)) := by
    rw [P.homogeneousSource_complexMap (w.sub n) (hmem (w.center n).re), htime]
  convert hlim using 1
  funext n
  exact hread n


end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile

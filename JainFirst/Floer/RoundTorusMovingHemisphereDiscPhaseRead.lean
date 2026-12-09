module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedTube
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseGeometry
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedReference
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseGeometry
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.RoundDiscProductTrineEquatorTrace
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedReference
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Native.BlockF2Branes

/-! Exact component-by-component physical first-mark trace, with actual
Cayley coordinates in the lower Clifford torus. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 85000

open JainFirst.Native.Slice.Block

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "L" => roundDiscEquatorModelLinear
local notation "V" => (Fin 3 → EuclideanSpace ℝ (Fin 1))
local notation "R" => (Fin 3 → ℝ)
local notation "C" => (Fin 3 → Circle)
local notation "Iᶜ" => LowerModel
local notation "Iᴿ" => 𝓘(ℝ, R)
local notation "Iⱽ" => 𝓘(ℝ, V)
local notation "T" => cliffordTorus (Fin 3)
local notation "B" => lowerBrane (0 : ℝ)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap
local notation "σ" => roundTorusMovingHemisphereDiscIndexedSlice
local notation "ev" => roundTorusMovingHemisphereDiscIndexedEvaluation
local notation "a(" p ")" => roundTorusMovingHemisphereDiscPointCoordinates p
local notation "b₁" => (⟨1, by simp⟩ : closedDisc)

theorem roundTorusMovingHemisphereDiscMarkedPhase_read (hq : 2 < q) (a : C) (x : U) :
    (B).embedding (roundTorusMovingHemisphereDiscMarkedPhase a (ev hq x)) = u hq a x 1 := by
  have he := roundTorusMovingHemisphereDiscIndexedEvaluation_read hq x
  funext i
  rw [roundTorusMovingHemisphereDiscLower_embedding_apply, roundTorusMovingHemisphereDiscIndexedMap_apply hq a x 1]
  fin_cases i
  · have he₀ : (ev hq x) 0 = (1 / 2 : ℝ) * (L (roundTorusMovingHemisphereDiscNativeValue hq (G x).1 b₁)).re :=
      congrFun he 0
    change (roundDiscSphereEquatorPoint (roundDiscEquatorCircleCurve (a 0) ((ev hq x) 0))).val =
      roundTorusMovingHemisphereDiscNativeMap hq (a 0) (G x).1 1
    obtain ⟨r, hr, hm⟩ := roundTorusMovingHemisphereDiscNativeMap_real_boundary hq (a 0) (G x).1 (1 : Circle)
    have hp : (circleInclusion (1 : Circle) : closedDisc) = b₁ := rfl
    have hr' : L (roundTorusMovingHemisphereDiscNativeValue hq (G x).1 b₁) = (r : ℂ) := by
      simpa only [hp, Circle.coe_one, one_mul] using hr
    rw [he₀, hr', Complex.ofReal_re, show (1 / 2 : ℝ) * r = r / 2 by ring, roundDiscEquatorCircleCurve_embed]
    simpa only [Circle.coe_one, mul_one] using hm.symm
  · have he₁ : (ev hq x) 1 = roundDiscEquatorNativeMarkedRead hq (G x).2.1 := congrFun he 1
    change (roundDiscSphereEquatorPoint (roundDiscEquatorCircleCurve (a 1) ((ev hq x) 1))).val =
      roundDiscEquatorNativeMap hq (a 1) (G x).2.1 1
    exact he₁.symm ▸ roundDiscEquatorNativeMarkedRead_lift hq (a 1) (G x).2.1
  · have he₂ : (ev hq x) 2 = roundDiscEquatorNativeMarkedRead hq (G x).2.2 := congrFun he 2
    change (roundDiscSphereEquatorPoint (roundDiscEquatorCircleCurve (a 2) ((ev hq x) 2))).val =
      roundDiscEquatorNativeMap hq (a 2) (G x).2.2 1
    exact he₂.symm ▸ roundDiscEquatorNativeMarkedRead_lift hq (a 2) (G x).2.2

end JainFirst.NativeInterface.V2

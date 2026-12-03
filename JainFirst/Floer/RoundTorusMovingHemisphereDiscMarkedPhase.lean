module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedTube
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseDerivative
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseRead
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

/-! Exact lifted first-mark phase in the actual lower Clifford brane, and
its fully ranked derivative in the literal extended chart at the given
true mark. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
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

/-- Actual lifted first-mark evaluation and rank exactly three at the
chosen point, over the literal sliced native completed derivative. -/
theorem exists_roundTorusMovingHemisphereDiscIndexedLiftedEval (hq : 2 < q) (p : T) :
    ∃ (Ue : Set U) (eval : (σ hq).ker → V), IsOpen Ue ∧ 0 ∈ Ue ∧
      (B).embedding a(p) = p.val ∧
      (∀ x : (σ hq).ker, x.val ∈ Ue → ∃ z : C,
        (B).embedding z = u hq a(p) x.val 1 ∧ z ∈ (extChartAt Iᶜ a(p)).source ∧
          eval x = extChartAt Iᶜ a(p) z - extChartAt Iᶜ a(p) a(p)) ∧
      HasFDerivAt eval (fderiv ℝ eval 0) 0 ∧
      ∀ v : V, ∃ x : (σ hq).ker, roundTorusMovingHemisphereDiscIndexedSlicedResidual hq x = 0 ∧
        fderiv ℝ eval 0 x = v := by
  let a := a(p)
  let χ := extChartAt Iᶜ a
  let c := roundTorusMovingHemisphereDiscMarkedPhase a
  let e : U →L[ℝ] R := ev hq
  let i : (σ hq).ker →L[ℝ] U := (σ hq).ker.subtypeL
  let ei : (σ hq).ker →L[ℝ] R := e.comp i
  let Ue := (c ∘ e) ⁻¹' χ.source
  let E₀ : (σ hq).ker → V := fun x ↦ χ (c (e x.val)) - χ a
  have hc : Continuous c := (contMDiff_roundTorusMovingHemisphereDiscMarkedPhase a).continuous
  have hU : IsOpen Ue := (isOpen_extChartAt_source a).preimage (hc.comp e.continuous)
  have h0 : (0 : U) ∈ Ue := by
    change c (e 0) ∈ χ.source
    have hc₀ : c 0 = a := roundTorusMovingHemisphereDiscMarkedPhase_zero a
    rw [e.map_zero, hc₀]
    exact mem_extChartAt_source a
  have ha : (B).embedding a = p.val := by
    funext j
    rw [roundTorusMovingHemisphereDiscLower_embedding_apply]
    change TiltedTorus.sphereCoordinates ((a j : ℂ) : OnePoint ℂ) = _
    rw [show TiltedTorus.sphereCoordinates ((a j : ℂ) : OnePoint ℂ) =
      OnePoint.homeomorphSphere ((a j : ℂ) : OnePoint ℂ) from roundRiemannSphere_apply _]
    exact Torus.pointCoordinates_apply p j
  obtain ⟨D, hD⟩ := exists_roundTorusMovingHemisphereDiscMarkedPhase_extChart_derivative a
  have he : HasFDerivAt E₀ (D.toContinuousLinearMap.comp (e.comp i)) 0 := by
    have hzi : (e.comp i) 0 = (0 : R) := (e.comp i).map_zero
    have H : HasFDerivAt (fun r : R ↦ χ (c r) - χ a) D.toContinuousLinearMap ((e.comp i) 0) :=
      hzi.symm ▸ hD
    have hi : HasFDerivAt ei ei (0 : (σ hq).ker) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) («E» := (σ hq).ker) («F» := R) (x := (0 : (σ hq).ker)) ei
    exact H.comp 0 hi
  refine ⟨Ue, E₀, hU, h0, ha, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨c (e x.val), roundTorusMovingHemisphereDiscMarkedPhase_read hq a x.val, hx, rfl⟩
  · simpa only [he.fderiv] using he
  · intro v
    obtain ⟨x, hx, hx'⟩ := (roundTorusMovingHemisphereDiscIndexedSliced_regular hq).2.2.2 (D.symm v)
    refine ⟨x, hx, ?_⟩
    rw [he.fderiv]
    change D (ev hq x.val) = v
    rw [hx', D.apply_symm_apply]

end JainFirst.NativeInterface.V2

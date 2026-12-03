module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedPhysicalCRComponents
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedSection
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedReadouts
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
public import JainFirst.Floer.RoundDiscProductEquatorOffShell
import all Mathlib.Basic.Complex.Basic
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedSection
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
import all JainFirst.Floer.RoundDiscProductEquatorOffShell
import all JainFirst.Floer.RoundDiscProductSection

/-! Exact physical nonlinear section of the selected original indexed
moving lower hemisphere, with its two actual constant factors. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 85000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Iℝ" => 𝓘(ℝ, ℂ)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "H" => roundTorusMovingHemisphereDiscIndexedTargetEquiv (q := q)
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "c" => roundDiscEquatorNativeMap
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap
local notation "fr" => roundTorusMovingHemisphereDiscIndexedFrame
local notation "A" => roundTorusMovingHemisphereDiscIndexedResidual (q := q)
local notation "f₁" => roundTorusMovingHemisphereDiscNativeSection
local notation "d₁" => roundTorusMovingHemisphereDiscNativeResidual (q := q)
local notation "f₂" => roundDiscEquatorNativeResidual (q := q)
local notation "J" => TiltedTorus.sphereStructure
local notation "J₀" => potentialProductStructure (Fin 3)

/-- Every state represented in the three actual smooth cores has the
literal native spherical Cauchy--Riemann section on the closed source. -/
theorem roundTorusMovingHemisphereDiscIndexedSection_ae_physical (hq : 2 < q)
    (a : Fin 3 → Circle) {x : U}
    (h₁ : (G x).1 ∈ roundTorusMovingHemisphereDiscNativeCore hq)
    (h₂ : (G x).2.1 ∈ roundDiscEquatorNativeCore hq) (h₃ : (G x).2.2 ∈ roundDiscEquatorNativeCore hq) :
    ContMDiffOn Iℝ Iπ ∞ (u hq a x) closedDisc ∧
      roundTorusMovingHemisphereDiscIndexedSection hq x =ᵐ[μ]
        fun z ↦ roundDiscPhysicalResidual (u hq a x) z (fr hq a x z) J₀ := by
  let m₁ := m hq (a 0) (G x).1
  let m₂ := c hq (a 1) (G x).2.1
  let m₃ := c hq (a 2) (G x).2.2
  have hm₁ := roundTorusMovingHemisphereDiscNativeCore_smooth hq (a 0) h₁
  have hm₂ := roundDiscEquatorNativeCore_smooth hq (a 1) h₂
  have hm₃ := roundDiscEquatorNativeCore_smooth hq (a 2) h₃
  have he : u hq a x = fun z ↦ ![m₁ z, m₂ z, m₃ z] :=
    funext (roundTorusMovingHemisphereDiscIndexedMap_apply hq a x)
  have hm : ContMDiffOn Iℝ Iπ ∞ (u hq a x) closedDisc := by
    rw [he]
    apply contMDiffOn_pi_iff.mpr
    intro i
    fin_cases i
    · exact hm₁
    · exact hm₂
    · exact hm₃
  refine ⟨hm, ?_⟩
  have hz : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [roundTorusMovingHemisphereDiscIndexedTargetEquiv_symm_ae
    (f₁ hq (G x).1, f₂ (G x).2.1, f₂ (G x).2.2),
    roundTorusMovingHemisphereDiscNativeSection_ae_physical hq (a 0) h₁,
    roundDiscEquatorNativeResidual_ae_physical hq (a 1) h₂,
    roundDiscEquatorNativeResidual_ae_physical hq (a 2) h₃, hz] with z hres ha hb hc hzo
  have hn : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hzo) ball_subset_closedBall
  have hi (i : Fin 3) : (fun w : ℂ ↦ u hq a x w i) = (fun w : ℂ ↦ ![m₁ w, m₂ w, m₃ w] i) := by
    rw [he]
  have hd (i : Fin 3) : MDifferentiableAt Iℝ (𝓡 2) (fun w : ℂ ↦ u hq a x w i) z := by
    rw [hi i]
    fin_cases i
    · exact (hm₁.contMDiffAt hn).mdifferentiableAt (by simp)
    · exact (hm₂.contMDiffAt hn).mdifferentiableAt (by simp)
    · exact (hm₃.contMDiffAt hn).mdifferentiableAt (by simp)
  let b₀ : F ≃L[ℝ] F := roundTorusMovingHemisphereDiscNativeFrame hq (a 0) (G x).1 z
  let b₁ : F ≃L[ℝ] F := roundDiscEquatorNativeFrame hq (a 1) (G x).2.1 z
  let b₂ : F ≃L[ℝ] F := roundDiscEquatorNativeFrame hq (a 2) (G x).2.2 z
  let d : Fin 3 → F ≃L[ℝ] F := ![b₀, b₁, b₂]
  have hf (v : E) (i : Fin 3) : fr hq a x z v i = d i (v i) := by
    have hpi := congrFun (roundTorusMovingHemisphereDiscIndexedFrame_apply hq a x z v) i
    fin_cases i <;> exact hpi
  have hh (i : Fin 3) := roundTorusMovingHemisphereDiscIndexedPhysicalCR_component
    (u hq a x) hzo hd (fr hq a x z) d hf i
  change (H).symm (f₁ hq (G x).1, f₂ (G x).2.1, f₂ (G x).2.2) z = _
  rw [hres, ha, hb, hc]
  funext i
  have hcomp := (hh i).symm
  rw [hi i] at hcomp
  fin_cases i <;> exact hcomp

end JainFirst.NativeInterface.V2

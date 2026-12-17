module

public import JainFirst.Pairwise.NativeBaseStageRetainedInverseWeight
public import JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground

/-!
# Original base-strip tails in the normalized retained end charts

The original local strip estimates give one positive decay rate for every
base strip of the same datum.  Pass those actual full-dart raw estimates
through the smooth ambient extension of any specified normalized chart.
The chart used for the inverse model is therefore also the chart used by
the physical end-frame construction, with no change of strip or weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeBaseStageRetained

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.StageGluing.RightInverse.Retained
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL)

/-- One genuine base-strip rate controls every supplied centered end
chart, including the two boundary derivatives within the closed strip. -/
theorem exists_baseStrip_normalizedEnd_tails :
    ∃ κ > (0 : ℝ),
      ∀ (input output : mixedStageChord G (P.data ∅) ∅)
        (u : Strip (P.data ∅) input output) (out : Bool)
        (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
          𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
          (Dart E → EuclideanSpace ℝ (Fin 2)) ∞),
        (if out then output else input).val chordStart ∈ ψ.source →
        ψ ((if out then output else input).val chordStart) = 0 →
        ∃ C > (0 : ℝ),
          ∀ᶠ x in (if out = true then (atBot : Filter ℝ) else atTop),
          ∀ t ∈ Icc (0 : ℝ) 1,
            stripMap (chordFlowStraightenedMap
              (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u) (x, t) ∈ ψ.source ∧
            ‖ψ (stripMap (chordFlowStraightenedMap
                (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u) (x, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ stripMap (chordFlowStraightenedMap
                (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u))
                Floer.closedStrip (x, t)‖ ≤ C * Real.exp (-κ * |x|) := by
  obtain ⟨κ, hκ, hTails⟩ := exists_baseStrip_raw_tails G φ P
  refine ⟨κ, hκ, ?_⟩
  intro input output u out ψ hψ hψ0
  let w := chordFlowStraightenedMap (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u
  let point := (if out then output else input).val chordStart
  let raw := rawOf w
  let ℓ : Filter ℝ := if out = true then atBot else atTop
  have hρ : Tendsto (fun x : ℝ ↦ Real.exp (-κ * |x|)) ℓ (𝓝 0) := by
    have habs : Tendsto (fun x : ℝ ↦ |x|) ℓ atTop := by
      cases out
      · exact tendsto_abs_atTop_atTop
      · exact tendsto_abs_atBot_atTop
    exact Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  obtain ⟨B, hB, hFull⟩ := exists_closedStrip_tail_C1_pi raw (rawPoint point)
    (Eventually.of_forall (fun x : ℝ ↦ Real.exp_nonneg (-κ * |x|)))
    (hTails input output u out)
  have hSmooth : ContDiffAt ℝ 1 (rawChart ψ) (rawPoint point) :=
    ((contDiffOn_rawChart ψ).contDiffAt ((isOpen_rawChartDomain ψ).mem_nhds
      (rawPoint_mem_rawChartDomain ψ hψ))).of_le (by simp)
  obtain ⟨C, hC, hC1⟩ := exists_closedStrip_tail_C1_comp (rawChart ψ) hSmooth hρ hB hFull
  have hlim : Tendsto (stripMap w) (ℓ ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 point) := by
    cases out
    · exact chordFlowStraightened_tendsto_end (sphereProductForm_isSymplectic (Dart E)) u false
    · exact chordFlowStraightened_tendsto_end (sphereProductForm_isSymplectic (Dart E)) u true
  have hSource := eventually_prod_principal_iff.mp
    (hlim.eventually (ψ.open_source.mem_nhds hψ))
  have hfun : rawChart ψ ∘ raw = ψ ∘ stripMap w := by
    funext z
    exact rawChart_raw ψ (stripMap w z)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hSource, hC1] with x hx hcx t ht
  refine ⟨hx t ht, ?_⟩
  have h := hcx t ht
  rw [hfun, rawChart_rawPoint, hψ0, sub_zero] at h
  rw [show rawChart ψ (raw (x, t)) = ψ (stripMap w (x, t)) from
    rawChart_raw ψ (stripMap w (x, t))] at h
  exact h

end JainFirst.Pairwise.NativeBaseStageRetained

module

public import JainFirst.Floer.GraphDiscPhysicalOrbit
public import JainFirst.Floer.GraphDiscPiSection
public import JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.GraphDiscPhysicalOrbit
import all JainFirst.Floer.GraphDiscPiSection
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.GraphDiscPiDomain
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductDomain
import all JainFirst.Floer.RoundDiscProductRawCoordinates

/-! Physical marked-source orbit jets in finite and binary graph factors.
The proof transports all three raw slots and computes the actual manifold
derivative of the same original product map. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

section Pi

variable {ι E H M : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

/-- Physical factor orbit jets assemble into the actual finite graph
completion in the genuine product tangent frame. -/
theorem graphDiscPiPhysicalOrbit (P : ι → ℂ → Submodule ℝ E)
    (u : ι → ℂ → M) (hu : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (u i) closedDisc)
    (b : ∀ i z, TangentSpace I (u i z) ≃L[ℝ] E)
    (x : W(graphDiscPiPlanes P)) (v : ℂ → ℂ)
    (hx : ∀ i, GraphDiscPhysicalOrbit (P i) (u i) (b i)
      (graphDiscPiDomainEquiv P x i) v) :
    GraphDiscPhysicalOrbit (graphDiscPiPlanes P) (fun z i ↦ u i z)
      (graphDiscPiFrame (fun z i ↦ u i z) b) x v := by
  choose ξ hξ hraw hphys using hx
  let η : ℂ → ι → E := fun z i ↦ ξ i z
  have hη : ContDiffOn ℝ ∞ η closedDisc := contDiffOn_pi.2 hξ
  refine ⟨η, hη, ?_, ?_⟩
  · have hi (i : ι) : ∀ᵐ z ∂μ,
        compactDiscRawSlotMap (ContinuousLinearMap.proj i) (x.val z) = jet (ξ i) z := by
      have h := hraw i
      rw [graphDiscPiDomainEquiv_val] at h
      filter_upwards [compactDiscRawSlotMapLp_ae (ContinuousLinearMap.proj i) x.val, h]
        with z hz hr
      exact hz.symm.trans hr
    have hz : ∀ᵐ z ∂μ, z ∈ closedDisc := by
      unfold surfaceMeasure
      exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
    filter_upwards [Filter.eventually_all.2 hi, hz] with z hi hz
    have hproj (i : ι) : compactDiscRawSlotMap (ContinuousLinearMap.proj i) (x.val z) =
        compactDiscRawSlotMap (ContinuousLinearMap.proj i) (jet η z) := by
      rw [compactDiscRawSlotMap_jet (ContinuousLinearMap.proj i) hη hz]
      exact hi i
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst (hproj i)
    · apply Prod.ext
      · funext i
        exact congrArg (fun w ↦ w.2.1) (hproj i)
      · funext i
        exact congrArg (fun w ↦ w.2.2) (hproj i)
  · intro z hz
    funext i
    rw [graphDiscPiFrame_apply]
    change ξ i z = b i z ((mfderivWithin 𝓘(ℝ, ℂ) (ModelWithCorners.pi fun _ : ι ↦ I)
      (fun z i ↦ u i z) closedDisc z ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm (v z))) i)
    rw [graphDiscPi_mfderivWithin_component (fun w i ↦ u i w) hz]
    · exact hphys i z hz
    · intro i
      exact ((hu i).contMDiffAt
        (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)).mdifferentiableAt (by simp)

end Pi

section Product

variable {E F H K M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M]
  [MetricSpace N] [ChartedSpace K N]

/-- The literal paired-dart completion retains both physical source
velocities through the true product tangent frame. -/
theorem graphDiscProductPhysicalOrbit (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F)
    (u : ℂ → M) (w : ℂ → N)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u closedDisc)
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ w closedDisc)
    (a : ∀ z, TangentSpace I (u z) ≃L[ℝ] E)
    (b : ∀ z, TangentSpace I' (w z) ≃L[ℝ] F)
    (x : W(fun z ↦ (P z).prod (Q z))) (v : ℂ → ℂ)
    (hx : GraphDiscPhysicalOrbit P u a (roundDiscProductDomainEquiv P Q x).1 v)
    (hy : GraphDiscPhysicalOrbit Q w b (roundDiscProductDomainEquiv P Q x).2 v) :
    GraphDiscPhysicalOrbit (fun z ↦ (P z).prod (Q z)) (fun z ↦ (u z, w z))
      (fun z ↦ roundDiscProductTangentFrame (a z) (b z)) x v := by
  obtain ⟨ξ, hξ, hξraw, hξphys⟩ := hx
  obtain ⟨η, hη, hηraw, hηphys⟩ := hy
  let G := roundDiscProductDomainEquiv (p := p) P Q
  let R := roundDiscProductRawEquiv (E := E) (F := F) (p := p)
  have he : R.symm ((G x).1.val, (G x).2.val) = x.val := by
    rw [roundDiscProductDomainEquiv_val P Q x, R.symm_apply_apply]
  refine ⟨fun z ↦ (ξ z, η z), hξ.prodMk hη, ?_, ?_⟩
  · have hz : ∀ᵐ z ∂μ, z ∈ closedDisc := by
      unfold surfaceMeasure
      exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
    rw [← he]
    change roundDiscProductRawJoinL ((G x).1.val, (G x).2.val) =ᵐ[μ] _
    filter_upwards [roundDiscProductRawJoinL_ae ((G x).1.val, (G x).2.val),
      hξraw, hηraw, hz] with z h hleft hright hclosed
    rw [h, show (G x).1.val z = jet ξ z from hleft,
      show (G x).2.val z = jet η z from hright,
      ← roundDiscProductJet ξ η hξ hη z hclosed, roundDiscProductSlotEquiv.symm_apply_apply]
  · intro z hz
    rw [mfderivWithin_prodMk ((hu.mdifferentiableOn (by simp)) z (ball_subset_closedBall hz))
      ((hw.mdifferentiableOn (by simp)) z (ball_subset_closedBall hz))
      (uniqueMDiffOn_closedDisc z (ball_subset_closedBall hz))]
    change (ξ z, η z) = (a z _, b z _)
    exact Prod.ext (hξphys z hz) (hηphys z hz)

end Product

end JainFirst.NativeInterface.V2

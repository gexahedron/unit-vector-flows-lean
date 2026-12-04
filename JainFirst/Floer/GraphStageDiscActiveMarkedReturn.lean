module

public import JainFirst.Floer.GraphStageDiscActiveMarkedScalar
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscReturnNative
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeReturnPhysical
import all JainFirst.Floer.GraphStageDiscActiveMarkedScalar
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscReturnNative
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarSlice
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarTube

/-! Every nearby weak zero in the actual native hemisphere source slice
is the explicitly constructed smooth return in those same coordinates. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option quotPrecheck false

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "G" => roundTorusMovingHemisphereDiscNativeEquiv (q := q)
local notation "σ" => fun hq : 2 < q ↦ (graphActiveHemisphereDiscNormalization hq).slice
local notation "S" => roundTorusMovingHemisphereDiscNativeSection
local notation "ret" => roundTorusMovingHemisphereDiscNativeReturn
local notation "Z" => GraphStageActiveHemisphereZero
local notation "z₀" => graphStageActiveHemisphereZeroOrigin
local notation "ev" => graphStageActiveHemisphereEvaluation

/-- The original physical return fixes the exact same centre slice. -/
theorem graphStageActiveHemisphereReturn_slice (hq : 2 < q) (r : ℝ) :
    (σ hq) (ret hq (2 * r)) = 0 := by
  rw [graphActiveHemisphereDiscNormalization_slice,
    roundTorusMovingHemisphereDiscNativeReturn, (G).apply_symm_apply,
    roundTorusMovingHemisphereDiscScalarSlice_zero_iff,
    roundTorusMovingHemisphereDiscScalarReturn_value,
    roundTorusMovingHemisphereDiscReturnCoordinate_zero_source]

/-- Its marked coordinate is exactly its physical Cayley parameter. -/
theorem graphStageActiveHemisphereReturn_evaluation (hq : 2 < q) (r : ℝ) :
    ev hq (ret hq (2 * r)) = r := by
  rw [graphStageActiveHemisphereEvaluation_apply,
    roundTorusMovingHemisphereDiscNativeReturn, (G).apply_symm_apply,
    roundTorusMovingHemisphereDiscScalarReturn_value]
  have h := roundTorusMovingHemisphereDiscReturnCoordinate_boundary (2 * r) (1 : Circle)
  rw [Circle.coe_one, one_mul] at h
  rw [h, Complex.ofReal_re]
  ring

/-- Every nearby actual nonlinear zero is equal, in the original
completed raw-jet source, to the explicit smooth marked return. -/
theorem exists_graphStageActiveHemisphereReturnChart (hq : 2 < q) :
    ∃ c : OpenPartialHomeomorph (Z hq) ℝ,
      z₀ hq ∈ c.source ∧ c (z₀ hq) = 0 ∧
      ∀ x ∈ c.source, c x = ev hq x.val.val ∧
        x.val.val = ret hq (2 * c x) := by
  obtain ⟨k, hk₀, hkz, hread⟩ := exists_graphStageActiveHemisphereMarkGerm hq
  let π : Z hq → W := fun x ↦ x.val.val
  have hπ : IsInducing π :=
    (Topology.IsInducing.subtypeVal (t := (σ hq).ker.carrier)).comp
      (Topology.IsInducing.subtypeVal (t := {x : (σ hq).ker | S hq x.val = 0}))
  obtain ⟨O, hO, hOC⟩ := hπ.isOpen_iff.1 k.open_source
  have hO₀ : (0 : W) ∈ O := (Set.ext_iff.1 hOC (z₀ hq)).2 hk₀
  let ρ : ℝ → W := fun r ↦ ret hq (2 * r)
  have hρ : Continuous ρ := (continuous_roundTorusMovingHemisphereDiscNativeReturn hq).comp
    (continuous_const.mul continuous_id)
  have hρ₀ : ρ 0 = 0 := by simp only [ρ, mul_zero, roundTorusMovingHemisphereDiscNativeReturn_zero]
  have hRet : ∀ᶠ r in 𝓝 (0 : ℝ), ρ r ∈ O :=
    hρ.continuousAt (hO.mem_nhds (hρ₀.symm ▸ hO₀))
  have ht := roundTorusMovingHemisphereDiscNative_tubularRealization hq (1 : Circle)
  have hRegion₀ : (0 : W) ∈ roundTorusMovingHemisphereDiscNativeRegion hq := ht.2.2.1 ht.2.1
  have hRegion : ∀ᶠ r in 𝓝 (0 : ℝ), ρ r ∈ roundTorusMovingHemisphereDiscNativeRegion hq :=
    hρ.continuousAt (ht.1.mem_nhds (hρ₀.symm ▸ hRegion₀))
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ρ r ∈ O ∧ S hq (ρ r) = 0 := by
    filter_upwards [hRet, hRegion] with r hr hR
    exact ⟨hr, roundTorusMovingHemisphereDiscNativeReturn_zero_section hq (1 : Circle) (2 * r) hR⟩
  obtain ⟨N, hN, hNo, hn⟩ := _root_.mem_nhds_iff.1 he
  let c := k.trans (OpenPartialHomeomorph.ofSet N hNo)
  have hc₀ : z₀ hq ∈ c.source := by
    refine ⟨hk₀, ?_⟩
    change k (z₀ hq) ∈ N
    rw [hkz]
    exact hn
  refine ⟨c, hc₀, hkz, ?_⟩
  intro x hx
  have hxk : x ∈ k.source := hx.1
  let r := k x
  have hr : r ∈ N := hx.2
  obtain ⟨hrO, hrZ⟩ := hN hr
  let y : Z hq := ⟨⟨ρ r, graphStageActiveHemisphereReturn_slice hq r⟩, hrZ⟩
  have hy : y ∈ k.source := (Set.ext_iff.1 hOC y).1 hrO
  have hyx : y = x := k.injOn hy hxk
    ((hread y hy).trans (graphStageActiveHemisphereReturn_evaluation hq r))
  exact ⟨hread x hxk, congrArg (fun z : Z hq ↦ z.val.val) hyx.symm⟩

end JainFirst.NativeInterface.V2

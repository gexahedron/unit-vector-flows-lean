module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedMarkGerm
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedReturn
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscPhaseChart
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscAffineSphere
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedMarkGerm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscMarkedReference

/-! Actual open chart of the original one-marked quotient in the selected
moving lower class.  Near zero the exact sliced physical representatives
are determined by the explicitly constructed smooth return in the very
same native state space. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 150000

open JainFirst.Native.Slice.Block

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "R" => (Fin 3 → ℝ)
local notation "C" => (Fin 3 → Circle)
local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "β" => roundTorusMovingHemisphereDiscClass
local notation "Q" => DiscModuli (L := T) J₀ 1 β
local notation "M" => MarkedDisc (L := T) J₀ 1 β
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "Z" => RoundTorusMovingHemisphereDiscIndexedZero
local notation "z₀" => roundTorusMovingHemisphereDiscIndexedZeroOrigin
local notation "σ" => roundTorusMovingHemisphereDiscIndexedSlice
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap
local notation "ev" => roundTorusMovingHemisphereDiscIndexedEvaluation
local notation "f" => roundTorusMovingHemisphereDiscIndexedSection
local notation "ret" => roundTorusMovingHemisphereDiscIndexedReturn
local notation "mk" => roundTorusMovingHemisphereDiscMarkedReference
local notation "a(" p ")" => roundTorusMovingHemisphereDiscPointCoordinates p
local notation "P" => roundTorusMovingHemisphereDiscPhaseChart

/-- Literal ambient inclusion of the same normalized zero carrier. -/
@[expose] def roundTorusMovingHemisphereDiscIndexedZeroProjection (hq : 2 < q) : Z hq → U := fun x ↦ x.val.val

@[simp] theorem roundTorusMovingHemisphereDiscIndexedZeroProjection_apply (hq : 2 < q) (x : Z hq) :
    roundTorusMovingHemisphereDiscIndexedZeroProjection hq x = x.val.val := rfl

@[simp] theorem roundTorusMovingHemisphereDiscIndexedZeroProjection_origin (hq : 2 < q) :
    roundTorusMovingHemisphereDiscIndexedZeroProjection hq (z₀ hq) = (0 : U) := by
  rw [roundTorusMovingHemisphereDiscIndexedZeroProjection_apply]
  unfold roundTorusMovingHemisphereDiscIndexedZeroOrigin
  rfl

theorem isInducing_roundTorusMovingHemisphereDiscIndexedZeroProjection (hq : 2 < q) :
    IsInducing (roundTorusMovingHemisphereDiscIndexedZeroProjection hq) :=
  (Topology.IsInducing.subtypeVal (t := (σ hq).ker.carrier)).comp
    (Topology.IsInducing.subtypeVal (t := {x : (σ hq).ker | f hq x.val = 0}))

theorem exists_roundTorusMovingHemisphereDiscMarkedQuotient (hq : 2 < q) (p : T) :
    ∃ Q₀ : OpenPartialHomeomorph (Z hq) Q,
      z₀ hq ∈ Q₀.source ∧ Q₀ (z₀ hq) = Quotient.mk _ (mk p) ∧
      ∀ x ∈ Q₀.source, ∃ w : M, w.mark 0 = ⟨1, by simp⟩ ∧
        EqOn w.map.val.toFun (u hq a(p) x.val.val) closedDisc ∧ Q₀ x = Quotient.mk _ w := by
  obtain ⟨k, hk₀, hkz, hread⟩ := exists_roundTorusMovingHemisphereDiscIndexedMarkGerm hq
  let π := roundTorusMovingHemisphereDiscIndexedZeroProjection hq
  have hπ : IsInducing π := isInducing_roundTorusMovingHemisphereDiscIndexedZeroProjection hq
  obtain ⟨O, hO, hOC⟩ := hπ.isOpen_iff.1 k.open_source
  have hO₀ : (0 : U) ∈ O := by
    simpa only [mem_preimage, π, roundTorusMovingHemisphereDiscIndexedZeroProjection_origin] using
      ((Set.ext_iff.1 hOC (z₀ hq)).2 hk₀)
  have hRet : ∀ᶠ r in 𝓝 (0 : R), ret hq r ∈ O :=
    (continuous_roundTorusMovingHemisphereDiscIndexedReturn hq).continuousAt
      (hO.mem_nhds (by simpa only [roundTorusMovingHemisphereDiscIndexedReturn_zero] using hO₀))
  have hZ := eventually_roundTorusMovingHemisphereDiscIndexedReturn_zero_section hq a(p)
  have he : ∀ᶠ r in 𝓝 (0 : R), ret hq r ∈ O ∧ f hq (ret hq r) = 0 := hRet.and hZ
  obtain ⟨N, hN, hNo, hn⟩ := _root_.mem_nhds_iff.1 he
  let k₁ := k.trans (OpenPartialHomeomorph.ofSet N hNo)
  let k₂ := k₁.trans (P a(p))
  let H : Q ≃ₜ T := roundTorusMovingHemisphereDiscEvaluationHomeomorph
  let Q₀ := k₂.trans H.symm.toOpenPartialHomeomorph
  have hT : (P a(p)).source = univ := roundTorusMovingHemisphereDiscPhaseChart_source a(p)
  have hQ₀ : z₀ hq ∈ Q₀.source := by
    refine ⟨⟨⟨hk₀, ?_⟩, ?_⟩, trivial⟩
    · change k (z₀ hq) ∈ N
      rw [hkz]
      exact hn
    · rw [hT]
      exact mem_univ _
  have hQz : Q₀ (z₀ hq) = Quotient.mk _ (mk p) := by
    change H.symm (P a(p) (k (z₀ hq))) = _
    rw [hkz, roundTorusMovingHemisphereDiscPhaseChart_zero,
      roundTorusMovingHemisphereDiscEvaluationHomeomorph_symm_apply]
  refine ⟨Q₀, hQ₀, hQz, ?_⟩
  intro x hx
  have hxk : x ∈ k.source := hx.1.1.1
  let r := k x
  have hr : r ∈ N := hx.1.1.2
  obtain ⟨hrO, hrZ⟩ := hN hr
  let y : Z hq := ⟨⟨ret hq r, roundTorusMovingHemisphereDiscIndexedReturn_slice hq r⟩, hrZ⟩
  have hy : y ∈ k.source := (Set.ext_iff.1 hOC y).1 hrO
  have hyx : y = x := k.injOn hy hxk ((hread y hy).trans (roundTorusMovingHemisphereDiscIndexedReturn_eval hq r))
  let p' := P a(p) r
  let w := mk p'
  refine ⟨w, roundTorusMovingHemisphereDiscMarkedReference_mark p', ?_, ?_⟩
  · intro z hz
    have hxret : x.val.val = ret hq r := congrArg (fun w : Z hq ↦ w.val.val) hyx.symm
    rw [hxret]
    have hm := roundTorusMovingHemisphereDiscIndexedReturn_map hq a(p) r hz
    change w.map.val z = u hq a(p) (ret hq r) z
    rw [hm]
    have hph := roundTorusMovingHemisphereDiscPhaseChart_coordinates a(p) r
    funext j
    rw [roundTorusMovingHemisphereDiscMarkedReference_map, hph]
    fin_cases j <;> rfl
  · change H.symm p' = _
    exact roundTorusMovingHemisphereDiscEvaluationHomeomorph_symm_apply p'

end JainFirst.NativeInterface.V2

module

public import JainFirst.Floer.V4.PairExistence.CompactSpatialSpliceCoefficients
public import Mathlib.Topology.MetricSpace.Thickening
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! One common fibre ball for the actual finite splice coefficients
around a compact family of stationary feature jets. -/

public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (E →L[ℝ] E)
local notation "FeatureJet" => (Z × (Point →L[ℝ] Z))

/-- The actual principal and lower-order functions are smooth on a
common fibre ball over a compact enlargement of the stationary jets. -/
theorem exists_compactSpliceCoefficientRegion (Φ : Z × E → E) (J : E → Endo)
    [ProperSpace (Point →L[ℝ] Z)]
    {K : Set FeatureJet} {O : Set (Z × E)} {V : Set E}
    (hK : IsCompact K) (hO : IsOpen O) (hV : IsOpen V)
    (hΦ : ContDiffOn ℝ ∞ Φ O) (hJ : ContDiffOn ℝ ∞ J V)
    (hStar : ∀ b ∈ K, (b.1,0) ∈ O ∧ Φ (b.1,0) ∈ V ∧ (fiberDerivative Φ (b.1,0)).IsInvertible) :
    ∃ (U : Set FeatureJet) (η r : ℝ), IsOpen U ∧ 0 < η ∧ 0 < r ∧
      IsCompact (cthickening η K) ∧ cthickening η K ⊆ U ∧
      ContDiffOn ℝ ∞ (compactSplicePrincipal Φ J) (U ×ˢ ball 0 r) ∧
      ContDiffOn ℝ ∞ (compactSpliceLowerOrder Φ J) (U ×ˢ ball 0 r) := by
  let d := fiberDerivative Φ
  have hd : ContinuousOn d O :=
    (hΦ.continuousOn_fderiv_of_isOpen hO (by simp)).clm_comp
      (continuousOn_const (c := ContinuousLinearMap.inr ℝ Z E))
  let Q := {p : Z × E | p ∈ O ∧ Φ p ∈ V ∧ (d p).IsInvertible}
  have hQ : IsOpen Q := by
    exact (hΦ.continuousOn.prodMk hd).isOpen_inter_preimage hO
      (hV.prod ContinuousLinearMap.isOpen_setOfPred_isInvertible)
  let read : FeatureJet × E → Z × E := fun q ↦ (q.1.1,q.2)
  have hRead : Continuous read := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hPre : IsOpen (read ⁻¹' Q) := hQ.preimage hRead
  have hKpre : K ×ˢ ({0} : Set E) ⊆ read ⁻¹' Q := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    have hZero : x = 0 := mem_singleton_iff.mp hx
    subst x
    exact hStar b hb
  obtain ⟨U,W,hU,hW,hKU,hW₀,hB⟩ := generalized_tube_lemma hK isCompact_singleton hPre hKpre
  have h₀ : (0 : E) ∈ W := hW₀ (mem_singleton _)
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h₀)
  obtain ⟨η,hη,hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hC : IsCompact (cthickening η K) := hK.cthickening
  have hS (b : FeatureJet × E) (hb : b ∈ U ×ˢ ball 0 r) :
      ContDiffAt ℝ ∞ (compactSplicePrincipal Φ J) b ∧ ContDiffAt ℝ ∞ (compactSpliceLowerOrder Φ J) b := by
    have h := hB ⟨hb.1,hrW hb.2⟩
    change read b ∈ O ∧ Φ (read b) ∈ V ∧ (fiberDerivative Φ (read b)).IsInvertible at h
    exact contDiffAt_compactSpliceCoefficients Φ J
      ((hΦ _ h.1).contDiffAt (hO.mem_nhds h.1))
      ((hJ _ h.2.1).contDiffAt (hV.mem_nhds h.2.1)) h.2.2
  exact ⟨U,η,r,hU,hη,hr,hC,hηU,fun b hb ↦ (hS b hb).1.contDiffWithinAt,
    fun b hb ↦ (hS b hb).2.contDiffWithinAt⟩

end JainFirst.Floer.V4

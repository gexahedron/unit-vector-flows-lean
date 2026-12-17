module

public import JainFirst.Analysis.CompactRangeSuperposition
public import JainFirst.Analysis.SpatialJetSection
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The joint relative strip section uses the same weighted slots and a
compact-window source for the parameter-dependent background velocity. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {α P Z : Type} [TopologicalSpace α]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The Banach parameter is constant across the strip; the second coordinate is the
varying bounded feature map used by the original Sobolev chart. -/
@[expose] def constantParameterFeature : (P × (α →ᵇ Z)) →L[ℝ] (α →ᵇ (P × Z)) := by
  let F (p : P × (α →ᵇ Z)) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ (p.1, p.2 z)) (continuous_const.prodMk p.2.continuous) ‖p‖
    (fun z ↦ max_le_max le_rfl (p.2.norm_coe_le_norm z))
  let L : (P × (α →ᵇ Z)) →ₗ[ℝ] (α →ᵇ (P × Z)) :=
    { toFun := F
      map_add' := fun p q ↦ BoundedContinuousFunction.ext (fun _ ↦ rfl)
      map_smul' := fun c p ↦ BoundedContinuousFunction.ext (fun _ ↦ rfl) }
  exact L.mkContinuous 1 (fun p ↦ by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg p)).2
      (fun z ↦ max_le_max le_rfl (p.2.norm_coe_le_norm z)))

@[simp] theorem constantParameterFeature_apply (p : P × (α →ᵇ Z)) (z : α) :
    constantParameterFeature p z = (p.1, p.2 z) := rfl

variable [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α]
  {V B X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

/-- Coefficient application to a fixed weighted slot is a continuous linear map in the
bounded coefficient field. -/
def applyWeightedCoefficient (u : Lp B p μ) : (α →ᵇ (B →L[ℝ] V)) →L[ℝ] Lp V p μ :=
  (ContinuousLinearMap.apply ℝ (Lp V p μ) u).comp
    ((Lp.operatorMultiplication (𝕜 := ℝ) (μ := μ) p).comp
      (BoundedContinuousFunction.toLpTop μ ℝ))

theorem applyWeightedCoefficient_ae (u : Lp B p μ) (F : α →ᵇ (B →L[ℝ] V)) :
    applyWeightedCoefficient u F =ᵐ[μ] fun z ↦ F z (u z) := by
  filter_upwards [Lp.operatorMultiplication_ae (BoundedContinuousFunction.toLpTop μ ℝ F) u,
    BoundedContinuousFunction.coeFn_toLpTop μ (𝕜 := ℝ) F] with z h₁ h₂
  exact h₁.trans (by rw [h₂])

variable (background : α →ᵇ Z) (read : X →L[ℝ] (α →ᵇ Z))

/-- Evaluation of the actual state together with the global Banach parameter. -/
@[expose] def relativeJetFeatures (q : X × P) : α →ᵇ (P × Z) :=
  constantParameterFeature (q.2, background + read q.1)

omit [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
@[simp] theorem relativeJetFeatures_apply (q : X × P) (z : α) :
    relativeJetFeatures background read q z = (q.2, background z + read q.1 z) := rfl

omit [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
theorem contDiff_relativeJetFeatures :
    ContDiff ℝ ∞ (relativeJetFeatures (P := P) background read) := by
  have h : ContDiff ℝ ∞ (fun q : X × P ↦ background + read q.1) :=
    ContDiff.add (contDiff_const (c := background)) (read.contDiff.comp contDiff_fst)
  exact constantParameterFeature.contDiff.comp (contDiff_snd.prodMk h)

/-- The difference from the fixed-parameter residual is a principal term on the existing
weighted transverse jet and a zeroth-order term on the weighted cutoff. -/
def relativeJetSection (base : X → Lp V p μ)
    (Dt : X →L[ℝ] Lp V p μ) (window : Lp ℝ p μ)
    (G : P × Z → V →L[ℝ] V) (C : P × Z → ℝ →L[ℝ] V) (U : Set (P × Z))
    (hG : ContinuousOn G U) (hC : ContinuousOn C U) (q : X × P) : Lp V p μ :=
  let a := relativeJetFeatures background read q
  base q.1 +
    applyWeightedCoefficient (Dt q.1) (boundedRangeComposition G U hG a) +
    applyWeightedCoefficient window (boundedRangeComposition C U hC a)

theorem relativeJetSection_ae (base : X → Lp V p μ)
    (Dt : X →L[ℝ] Lp V p μ) (window : Lp ℝ p μ)
    (G : P × Z → V →L[ℝ] V) (C : P × Z → ℝ →L[ℝ] V) (U : Set (P × Z))
    (hG : ContinuousOn G U) (hC : ContinuousOn C U) (q : X × P)
    {K : Set (P × Z)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hKq : range (relativeJetFeatures background read q) ⊆ K) :
    relativeJetSection background read base Dt window G C U hG hC q =ᵐ[μ] fun z ↦
      base q.1 z + G (q.2, background z + read q.1 z) (Dt q.1 z) +
        C (q.2, background z + read q.1 z) (window z) := by
  let f := relativeJetFeatures background read q
  let F₁ := boundedRangeComposition G U hG f
  let F₂ := boundedRangeComposition C U hC f
  let v₁ := applyWeightedCoefficient (Dt q.1) F₁
  let v₂ := applyWeightedCoefficient window F₂
  have hm (z : α) : f z ∈ U := hKU (hKq (mem_range_self z))
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (hG.mono hKU)
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn (hC.mono hKU)
  filter_upwards [applyWeightedCoefficient_ae (Dt q.1) F₁, applyWeightedCoefficient_ae window F₂,
    Lp.coeFn_add (base q.1 + v₁) v₂, Lp.coeFn_add (base q.1) v₁] with z hz₁ hz₂ hz₃ hz₄
  change (base q.1 + v₁ + v₂) z = _
  rw [hz₃, Pi.add_apply, hz₄, Pi.add_apply]
  rw [show v₁ z = _ from hz₁, show v₂ z = _ from hz₂]
  change base q.1 z + boundedRangeComposition G U hG f z (Dt q.1 z) +
    boundedRangeComposition C U hC f z (window z) = _
  rw [boundedRangeComposition_apply _ _ _ _ hm ⟨B₁, fun w ↦ hB₁ _ (hKq (mem_range_self w))⟩,
    boundedRangeComposition_apply _ _ _ _ hm ⟨B₂, fun w ↦ hB₂ _ (hKq (mem_range_self w))⟩]
  rfl

/-- Joint smoothness on the original Banach state and parameter norm. Compactness
is only required for the actual feature range at the point being differentiated. -/
theorem contDiffAt_relativeJetSection {base : X → Lp V p μ}
    (Dt : X →L[ℝ] Lp V p μ) (window : Lp ℝ p μ)
    {G : P × Z → V →L[ℝ] V} {C : P × Z → ℝ →L[ℝ] V} {U : Set (P × Z)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hC : ContDiffOn ℝ ∞ C U) (q : X × P)
    (hb : ContDiffAt ℝ ∞ base q.1) {K : Set (P × Z)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hKq : range (relativeJetFeatures background read q) ⊆ K) :
    ContDiffAt ℝ ∞
      (relativeJetSection background read base Dt window G C U hG.continuousOn hC.continuousOn) q := by
  let a := relativeJetFeatures background read q
  have hf := (contDiff_relativeJetFeatures (P := P) background read).contDiffAt (x := q)
  have hG' := (contDiffAt_boundedRangeComposition_of_isCompact hU hG a hK hKU hKq).comp q hf
  have hC' := (contDiffAt_boundedRangeComposition_of_isCompact hU hC a hK hKU hKq).comp q hf
  have hg := ((Lp.operatorMultiplication (𝕜 := ℝ) (μ := μ) p).contDiff.comp
    (BoundedContinuousFunction.toLpTop (E := V →L[ℝ] V) μ ℝ).contDiff).contDiffAt.comp q hG'
  have hc := (applyWeightedCoefficient window).contDiff.contDiffAt.comp q hC'
  have ht : ContDiffAt ℝ ∞ (fun z : X × P ↦ Dt z.1) q :=
    (Dt.contDiff.comp contDiff_fst).contDiffAt
  exact ContDiffAt.add (ContDiffAt.add (hb.comp q contDiffAt_fst) (hg.clm_apply ht)) hc

/-- The ordinary Banach derivative in the relative parameter is the exact
pointwise coefficient derivative on the same weighted state slots. -/
theorem exists_hasFDerivAt_relativeJetSection_parameter (base : X → Lp V p μ)
    (Dt : X →L[ℝ] Lp V p μ) (window : Lp ℝ p μ)
    {G : P × Z → V →L[ℝ] V} {C : P × Z → ℝ →L[ℝ] V} {U : Set (P × Z)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hC : ContDiffOn ℝ ∞ C U)
    (x : X) (rParam : P) {K : Set (P × Z)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hKq : range (relativeJetFeatures background read (x, rParam)) ⊆ K) :
    ∃ L : P →L[ℝ] Lp V p μ,
      HasFDerivAt (fun param ↦ relativeJetSection background read base Dt window G C U
        hG.continuousOn hC.continuousOn (x, param)) L rParam ∧
      ∀ a : P, L a =ᵐ[μ] fun z ↦
        (fderiv ℝ G (rParam, background z + read x z) (a, 0)) (Dt x z) +
          (fderiv ℝ C (rParam, background z + read x z) (a, 0)) (window z) := by
  let f (param : P) := relativeJetFeatures background read (x, param)
  let R := constantParameterFeature.comp (ContinuousLinearMap.inl ℝ P (α →ᵇ Z))
  have hi : HasFDerivAt (fun a : P ↦ (a, background + read x))
      (ContinuousLinearMap.inl ℝ P (α →ᵇ Z)) rParam := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (ContinuousLinearMap.inl ℝ P (α →ᵇ Z)).hasFDerivAt.add_const ((0 : P), background + read x)
  have hf : HasFDerivAt f R rParam :=
    (constantParameterFeature (P := P) (Z := Z) (α := α)).hasFDerivAt.comp rParam hi
  obtain ⟨Φ, hΦ, hDΦ⟩ := hasFDerivAt_boundedRangeComposition_of_isCompact hU hG (f rParam) hK hKU hKq
  obtain ⟨Ψ, hΨ, hDΨ⟩ := hasFDerivAt_boundedRangeComposition_of_isCompact hU hC (f rParam) hK hKU hKq
  let u : (α →ᵇ (V →L[ℝ] V)) →L[ℝ] Lp V p μ := applyWeightedCoefficient (Dt x)
  let v : (α →ᵇ (ℝ →L[ℝ] V)) →L[ℝ] Lp V p μ := applyWeightedCoefficient window
  let L₁ : P →L[ℝ] Lp V p μ := u.comp ((BoundedContinuousFunction.applyCLM Φ).comp R)
  let L₂ : P →L[ℝ] Lp V p μ := v.comp ((BoundedContinuousFunction.applyCLM Ψ).comp R)
  have hu := ContinuousLinearMap.hasFDerivAt (x := boundedRangeComposition G U hG.continuousOn (f rParam)) u
  have hv := ContinuousLinearMap.hasFDerivAt (x := boundedRangeComposition C U hC.continuousOn (f rParam)) v
  have h₁ : HasFDerivAt (fun a ↦ u (boundedRangeComposition G U hG.continuousOn (f a))) L₁ rParam := by
    simpa only [L₁, Function.comp_def] using hu.comp rParam (hDΦ.comp rParam hf)
  have h₂ : HasFDerivAt (fun a ↦ v (boundedRangeComposition C U hC.continuousOn (f a))) L₂ rParam := by
    simpa only [L₂, Function.comp_def] using hv.comp rParam (hDΨ.comp rParam hf)
  refine ⟨L₁ + L₂, ?_, fun a ↦ ?_⟩
  · have h := ((hasFDerivAt_const (base x) rParam).add h₁).add h₂
    rw [zero_add] at h
    exact h
  · filter_upwards [applyWeightedCoefficient_ae (Dt x) (BoundedContinuousFunction.applyCLM Φ (R a)),
      applyWeightedCoefficient_ae window (BoundedContinuousFunction.applyCLM Ψ (R a)),
      Lp.coeFn_add (L₁ a) (L₂ a)] with z hz₁ hz₂ hz₃
    change (L₁ a + L₂ a) z = _
    rw [hz₃, Pi.add_apply, show L₁ a z = _ from hz₁, show L₂ a z = _ from hz₂,
      BoundedContinuousFunction.applyCLM_apply, BoundedContinuousFunction.applyCLM_apply, hΦ, hΨ]
    rfl

end JainFirst.Analysis

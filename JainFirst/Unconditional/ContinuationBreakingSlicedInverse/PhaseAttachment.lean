module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound

/-!
# Identifying and bounding a supplied physical phase on its original source

The original coordinate region is an open neighbourhood of zero. Therefore
its physical pullback determines a continuous linear functional on the whole
weighted source uniquely. An exact full-ball inverse-coordinate identity
identifies that supplied functional with the original compactly supported
source reader. The uniform phase estimate then applies without choosing a
new physical phase or changing its kernel.

The full-ball identity is geometric input to this attachment, not a phase
norm or inverse-operator estimate. Its realization on each retained native
continuation family remains a separate construction. The physical integral
and coordinate-change argument use the original definitions from
`NativeTrinePhysicalPhaseSlicesPhysical`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ, Point)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section RegionalUniqueness

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Equality of the physical pullbacks on the original open coordinate
region determines the two functionals on the entire completed source. -/
theorem continuousLinearMap_eq_of_region
    (L M : X →L[ℝ] Y) {U : Set X} (hU : IsOpen U) (hzero : (0 : X) ∈ U)
    (h : ∀ x ∈ U, L x = M x) : L = M := by
  have heq : (L : X → Y) =ᶠ[𝓝 (0 : X)] (M : X → Y) :=
    Filter.mem_of_superset (hU.mem_nhds hzero) (fun x hx ↦ h x hx)
  simpa only [ContinuousLinearMap.fderiv] using (heq.fderiv_eq (𝕜 := ℝ))

end RegionalUniqueness

section PhysicalAttachment

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (K : InteriorPhaseTest E)

/-- The literal original source functional written on the fixed compact
support of its test, using the same tube's actual bounded value reader. -/
theorem sourceFunctional_apply_shifted_tube
    (hδ : 0 ≤ δ) (T : SpatialStripTube I (M := M) δ planes)
    (a : ℝ) (e : E ≃L[ℝ] E) (x : StripW1p δ planes 4) :
    K.sourceFunctional hδ a e x =
      ∫ w in tsupport K.cutoff,
        K.cutoff w * K.covector (e (T.fullBoundedValue x (w - (a, 0)))) ∂ν := by
  change K.ambientFunctional δ hδ a e x.val = _
  rw [K.ambientFunctional_apply_tube hδ T x a e]
  let g : Point → ℝ := fun w ↦
    K.cutoff w * K.covector (e (T.fullBoundedValue x (w - (a, 0))))
  have hshift :
      (∫ z, K.cutoff (z + (a, 0)) * K.covector (e (T.fullBoundedValue x z)) ∂ν) =
        ∫ w, g w ∂ν := by
    have hm : MeasurableEmbedding (fun z : Point ↦ z + (a, 0)) :=
      (Homeomorph.addRight ((a, 0) : Point)).measurableEmbedding
    simpa only [g, add_sub_cancel_right] using
      (measurePreserving_nativeStripShift a).integral_comp hm g
  rw [hshift]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun w hw ↦ by simp [g, image_eq_zero_of_notMem_tsupport hw])).symm

/-- The original reference inverse reads the transported source value at
every point of its fixed compact support. The hypothesis compares the
actual tubes on their full original displacement ball. -/
theorem reference_inverse_readback_of_full_ball
    (C : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E)) (ModelWithCorners.prod IP I)
      (Point × E) (Point × M) ∞)
    (a₀ : ℝ) (T : SpatialStripTube I (M := M) δ planes)
    (a : ℝ) (e : E ≃L[ℝ] E)
    (hball : ∀ w ∈ tsupport K.cutoff, ∀ v ∈ ball (0 : E) T.radius,
      (w - (a₀, 0), e v) ∈ C.source ∧
      C (w - (a₀, 0), e v) = (w - (a₀, 0), T.tube (w - (a, 0), v)))
    (x : StripW1p δ planes 4) (hx : x ∈ T.region)
    (w : Point) (hw : w ∈ tsupport K.cutoff) :
    (C.symm (w - (a₀, 0), shiftedPhysicalMap a (T.map x) w)).2 =
      e (T.fullBoundedValue x (w - (a, 0))) := by
  have hwclosed : w - (a, 0) ∈ Floer.closedStrip := by
    change (w - (a, 0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_sub, sub_zero]
    exact Ioo_subset_Icc_self (K.interior hw)
  have hv : T.fullBoundedValue x (w - (a, 0)) ∈ ball (0 : E) T.radius := by
    rw [T.fullBoundedValue_apply]
    exact T.value_ball hx _
  obtain ⟨hsource, hforward⟩ := hball w hw _ hv
  have hmap : shiftedPhysicalMap a (T.map x) w =
      T.tube (w - (a, 0), T.fullBoundedValue x (w - (a, 0))) :=
    T.stripMap_eq_tube_fullBoundedValue hx hwclosed
  rw [← hmap] at hforward
  exact congrArg (fun z : Point × E ↦ z.2)
    ((congrArg (fun z : Point × M ↦ C.symm z) hforward).symm.trans
      (C.left_inv hsource))

/-- A supplied whole-region physical pullback is the original source
functional. No equality of independently selected phase records, source
norms or reference charts is assumed. The only chart comparison is the
explicit full-ball geometric identity. -/
theorem physicalFunctional_eq_sourceFunctional_of_full_ball
    (C : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E)) (ModelWithCorners.prod IP I)
      (Point × E) (Point × M) ∞)
    (a₀ : ℝ) (hδ : 0 ≤ δ) (T : SpatialStripTube I (M := M) δ planes)
    (a : ℝ) (e : E ≃L[ℝ] E)
    (L : StripW1p δ planes 4 →L[ℝ] ℝ)
    (hball : ∀ w ∈ tsupport K.cutoff, ∀ v ∈ ball (0 : E) T.radius,
      (w - (a₀, 0), e v) ∈ C.source ∧
      C (w - (a₀, 0), e v) = (w - (a₀, 0), T.tube (w - (a, 0), v)))
    (hpullback : ∀ x ∈ T.region,
      physicalPhase K C a₀ (ContinuousLinearEquiv.refl ℝ E)
        (shiftedPhysicalMap a (T.map x)) = L x) :
    L = K.sourceFunctional hδ a e := by
  apply continuousLinearMap_eq_of_region L _ T.region_isOpen T.zero_mem_region
  intro x hx
  rw [← hpullback x hx, sourceFunctional_apply_shifted_tube K hδ T a e x]
  apply setIntegral_congr_fun (isClosed_tsupport K.cutoff).measurableSet
  intro w hw
  change K.cutoff w * K.covector
      (C.symm (w - (a₀, 0), shiftedPhysicalMap a (T.map x) w)).2 = _
  rw [reference_inverse_readback_of_full_ball K C a₀ T a e hball x hx w hw]

/-- A fixed actual reference tube supplies the chart identity in the
preceding theorem. Its full original radius and inverse chart are retained;
the only comparison is equality of the physical tubes on that full ball. -/
theorem physicalFunctional_eq_sourceFunctional_of_reference_tube
    {planes₀ : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ planes₀)
    (C : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E)) (ModelWithCorners.prod IP I)
      (Point × E) (Point × M) ∞)
    (hsource : C.source = Floer.openStrip ×ˢ ball (0 : E) S.radius)
    (hgraph : (C : Point × E → Point × M) = augmentedTube S)
    (a₀ : ℝ) (hδ : 0 ≤ δ) (T : SpatialStripTube I (M := M) δ planes)
    (a : ℝ) (e : E ≃ₗᵢ[ℝ] E)
    (L : StripW1p δ planes 4 →L[ℝ] ℝ)
    (hradius : T.radius = S.radius)
    (hplateau : ∀ w ∈ tsupport K.cutoff, ∀ v ∈ ball (0 : E) T.radius,
      S.tube (w - (a₀, 0), e v) = T.tube (w - (a, 0), v))
    (hpullback : ∀ x ∈ T.region,
      physicalPhase K C a₀ (ContinuousLinearEquiv.refl ℝ E)
        (shiftedPhysicalMap a (T.map x)) = L x) :
    L = K.sourceFunctional hδ a e.toContinuousLinearEquiv := by
  apply physicalFunctional_eq_sourceFunctional_of_full_ball K C a₀ hδ
    T a e.toContinuousLinearEquiv L ?_ hpullback
  intro w hw v hv
  have hwopen : w - (a₀, 0) ∈ Floer.openStrip := by
    change (w - (a₀, 0)).2 ∈ Ioo (0 : ℝ) 1
    have hi : w.2 ∈ Ioo (0 : ℝ) 1 := K.interior hw
    simpa only [Prod.snd_sub, sub_zero] using hi
  have hnorm : e v ∈ ball (0 : E) S.radius := by
    simpa only [mem_ball, dist_zero_right, e.norm_map, hradius] using hv
  refine ⟨?_, ?_⟩
  · rw [hsource]
    exact ⟨hwopen, hnorm⟩
  · rw [hgraph]
    change (w - (a₀, 0), S.tube (w - (a₀, 0), e v)) = _
    rw [hplateau w hw v hv]

end PhysicalAttachment

section FamilyBound

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} (K : InteriorPhaseTest E)
  (C : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, E)) (ModelWithCorners.prod IP I)
    (Point × E) (Point × M) ∞) (a₀ : ℝ) (hδ : 0 ≤ δ)
  {Q : Type} {planes : Q → Bool → ℝ → Submodule ℝ E}
  (T : ∀ q : Q, SpatialStripTube I (M := M) δ (planes q))
  (a : Q → ℝ) (e : Q → E ≃ₗᵢ[ℝ] E)
  (L : ∀ q : Q, StripW1p δ (planes q) 4 →L[ℝ] ℝ)
  (hball : ∀ q w, w ∈ tsupport K.cutoff → ∀ v ∈ ball (0 : E) (T q).radius,
    (w - (a₀, 0), e q v) ∈ C.source ∧
    C (w - (a₀, 0), e q v) = (w - (a₀, 0), (T q).tube (w - (a q, 0), v)))
  (hpullback : ∀ q x, x ∈ (T q).region →
    physicalPhase K C a₀ (ContinuousLinearEquiv.refl ℝ E)
      (shiftedPhysicalMap (a q) ((T q).map x)) = L q x)

include hδ hball hpullback

/-- One bound for the same supplied physical functional over an arbitrary
family of original tubes, trace planes, shifts and isometric comparisons.
The fixed physical reference and all functionals are retained literally. -/
theorem exists_uniform_neckScaled_physicalFunctional_bound :
    ∃ B > (0 : ℝ), ∀ q,
      ‖Real.exp (δ * |a q|) • L q‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := K.exists_uniform_neckScaled_source_bound_isometries δ hδ
  refine ⟨B, hB, fun q ↦ ?_⟩
  rw [physicalFunctional_eq_sourceFunctional_of_full_ball K C a₀ hδ
    (T q) (a q) (e q).toContinuousLinearEquiv (L q) (hball q) (hpullback q)]
  exact hbound (e q) (a q) (planes q)

/-- The same original physical functionals decay at the original weight;
this bounds their actual dual norms without changing the source spaces. -/
theorem exists_uniform_physicalFunctional_decay_bound :
    ∃ B > (0 : ℝ), ∀ q,
      ‖L q‖ ≤ B * Real.exp (-δ * |a q|) := by
  obtain ⟨B, hB, hbound⟩ := K.exists_uniform_source_decay_bound_isometries δ hδ
  refine ⟨B, hB, fun q ↦ ?_⟩
  rw [physicalFunctional_eq_sourceFunctional_of_full_ball K C a₀ hδ
    (T q) (a q) (e q).toContinuousLinearEquiv (L q) (hball q) (hpullback q)]
  exact hbound (e q) (a q) (planes q)

end FamilyBound

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse

module

public import JainFirst.Unconditional.DiscRightInverse.DiscChart

/-!
# What the disc evaluation reads (lane `disc_right_inverse`, part D2)

The disc evaluation of a packaged chart is, by definition, the derivative at `0` of the literal
intrinsic evaluation `x ↦ extChartAt brane.model y (z x) - extChartAt brane.model y y` at the mark
`1`, where `brane.embedding (z x) = map x 1` and `y = evaluation.centre`.

`DiscFaceChart.discEvaluation_reading`: for every element `v` of the marked slice that is the
weighted jet of a smooth field `ξ` on the closed disc, the tangent map of the brane embedding at
`y` sends `discEvaluation v` to the tangent vector `(frame 0 1)⁻¹ (ξ 1)` of the variation at the
mark. So the disc evaluation is the brane-chart reading at `y` of the variation's tangent vector at
the node, the same reading as the node evaluation of the strip side (`nodeEvaluation_spec`).

The hypotheses are the smooth structure of the brane carrier and the differentiability of the brane
embedding at `y` (both hold for the face branes, `Disc.lean`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance discReadingSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {brane : BraneData I M} {J : SmoothAlmostComplexStructure I M}
  {L : Set M} {μL : DiscClass L → ℤ} {p₀ : L} {a : MaslovTwoEvaluationFiber J μL p₀}
  {q : ℝ≥0∞} [Fact (1 ≤ q)]

local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc

theorem one_mem_closedDisc' : (1 : ℂ) ∈ Floer.closedDisc := by
  simp [Floer.closedDisc]

/-- **The disc evaluation reads the tangent vector of the variation at the mark.** -/
theorem DiscFaceChart.discEvaluation_reading (c : DiscFaceChart brane J a q)
    (hM : IsManifold brane.model 1 brane.carrier)
    (hemb : MDifferentiableAt brane.model I brane.embedding c.evaluation.centre)
    (v : c.source) (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hv : (v.val.val : ℂ → E × E × E) =ᵐ[μD] surfaceJet compactDiscNorm Floer.closedDisc ξ) :
    mfderiv brane.model I brane.embedding c.evaluation.centre (c.discEvaluation v) =
      (c.marked.frame 0 1).symm (ξ 1) := by
  let y := c.evaluation.centre
  let φ := extChartAt brane.model y
  let c₀ : brane.modelSpace := φ y
  let g : ℝ → brane.modelSpace := fun t ↦ c.evaluation.evaluation (t • v) + c₀
  -- the states `t • v` lie in the evaluation region for small `t`
  have hcont : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ c.evaluation.region := by
    have h0 : (fun t : ℝ ↦ t • v) 0 ∈ c.evaluation.region := by
      simpa using c.evaluation.zero_mem
    exact hcont.continuousAt.preimage_mem_nhds (c.evaluation.open_region.mem_nhds h0)
  -- the physical lift through the brane chart
  have hlift : ∀ᶠ t in 𝓝 (0 : ℝ), (φ.symm (g t) ∈ φ.source ∧ g t ∈ range brane.model) ∧
      c.marked.map (0 + t • v.val) 1 = brane.embedding (φ.symm (g t)) := by
    filter_upwards [hev] with t ht
    obtain ⟨w, hw, hws, he⟩ := c.evaluation.lift (t • v) ht
    have hgw : g t = φ w := by
      change c.evaluation.evaluation (t • v) + c₀ = φ w
      rw [he]
      abel
    have hsymm : φ.symm (g t) = w := by
      rw [hgw]
      exact φ.left_inv hws
    refine ⟨⟨hsymm ▸ hws, ?_⟩, ?_⟩
    · rw [hgw]
      exact extChartAt_target_subset_range y (φ.map_source hws)
    · rw [hsymm, hw, zero_add]
      rfl
  -- derivative of the left side: the physical state variation at the mark
  have hL := c.geometry.state_variation 0 c.marked.zero_core ξ v.val hξ hv 1 one_mem_closedDisc'
  -- derivative of the right side: embedding ∘ inverse chart ∘ evaluation
  have hg : HasFDerivAt g ((1 : ℝ →L[ℝ] ℝ).smulRight (c.discEvaluation v)) 0 := by
    have hsm : HasFDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const v
    have he : HasFDerivAt c.evaluation.evaluation c.discEvaluation ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact c.discEvaluation_hasFDerivAt
    have hc := (he.comp (0 : ℝ) hsm).add_const c₀
    have hD : c.discEvaluation.comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (c.discEvaluation v) := by
      ext
      simp
    rw [hD] at hc
    exact hc
  have hg0 : g 0 = c₀ := by
    change c.evaluation.evaluation ((0 : ℝ) • v) + c₀ = c₀
    rw [zero_smul, c.evaluation.evaluation_zero, zero_add]
  have hgm : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, brane.modelSpace) g 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (c.discEvaluation v)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hg
  have hS : g ⁻¹' range brane.model ∈ 𝓝 (0 : ℝ) := by
    filter_upwards [hlift] with t ht
    exact ht.1.2
  have := hM
  have hsymm : HasMFDerivWithinAt 𝓘(ℝ, brane.modelSpace) brane.model φ.symm
      (range brane.model) (g 0) (mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm
        (range brane.model) c₀) := by
    have hmem : c₀ ∈ φ.target := mem_extChartAt_target y
    have hd := (mdifferentiableWithinAt_extChartAt_symm (I := brane.model) hmem).hasMFDerivWithinAt
    rw [hg0]
    exact hd
  have hcomp : HasMFDerivAt 𝓘(ℝ) brane.model (φ.symm ∘ g) 0
      ((mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (c.discEvaluation v))) :=
    (HasMFDerivWithinAt.comp (0 : ℝ) hsymm (hgm.hasMFDerivWithinAt (s := g ⁻¹' range brane.model))
      subset_rfl).hasMFDerivAt hS
  have hy : (φ.symm ∘ g) 0 = y := by
    change φ.symm (g 0) = y
    rw [hg0]
    exact φ.left_inv (mem_extChartAt_source y)
  have hembd : HasMFDerivAt brane.model I brane.embedding ((φ.symm ∘ g) 0)
      (mfderiv brane.model I brane.embedding y) := by
    rw [hy]
    exact hemb.hasMFDerivAt
  have hR := hembd.comp (0 : ℝ) hcomp
  have hL' : HasMFDerivAt 𝓘(ℝ) I (brane.embedding ∘ (φ.symm ∘ g)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((c.marked.frame 0 1).symm (ξ 1))) := by
    refine hL.congr_of_eventuallyEq ?_
    filter_upwards [hlift] with t ht
    exact ht.2.symm
  have huniq := hL'.mfderiv.symm.trans hR.mfderiv
  have happ : (1 : ℝ) • (c.marked.frame 0 1).symm (ξ 1) =
      mfderiv brane.model I brane.embedding y
        (mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀
          ((1 : ℝ) • c.discEvaluation v)) := DFunLike.congr_fun huniq 1
  have hid : mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀ =
      ContinuousLinearMap.id ℝ _ := mfderivWithin_range_extChartAt_symm
  have h2 : mfderivWithin 𝓘(ℝ, brane.modelSpace) brane.model φ.symm (range brane.model) c₀
      ((1 : ℝ) • c.discEvaluation v) = c.discEvaluation v := by
    rw [hid]
    exact one_smul ℝ _
  rw [h2] at happ
  exact ((one_smul ℝ _).symm.trans happ).symm

end JainFirst.Unconditional.DiscRightInverse

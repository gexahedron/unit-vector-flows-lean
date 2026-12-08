module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootChildRays

/-! The two physical rays of a true same-edge cylindrical disc pair.
Unlike a level root, the limiting outer ray is the original packed
parent map near its actual finite attachment coordinate. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {D' : ContinuationData form} {p : R2} {lo hi K : Set M}

/-- The inner infinity mark and outer finite mark admit true sampled
rays with the same original clock. This gives the literal arguments
to the native threshold-flex charged-probe theorem without assuming
no neck or small mass. -/
theorem native_cylindrical_packed_disc_same_edge_actual_rays
    (a : ℕ → ℝ) (top : Bool)
    {c₀ c₁ : ℕ → ℂ} {r₀ r₁ : ℕ → ℝ} {F₀ F₁ : Finset ℂ} {v₀ v₁ : ℂ → M}
    (T₀ : FrozenPayloadOnChart D' p lo hi K v₀ HP)
    (T₁ : FrozenPayloadOnChart D' p lo hi K v₁ HP)
    (hM₀ : NativePhysicalAffineMapReadback u σ c₀ r₀ v₀ HP F₀)
    (hM₁ : NativePhysicalAffineMapReadback u σ c₁ r₁ v₁ HP F₁)
    (hS₀ : NativePhysicalChartShape c₀ r₀ HP)
    (hS₁ : NativePhysicalChartShape c₁ r₁ HP)
    (hE₀ : hS₀.edge = some top) (hE₁ : hS₁.edge = some top)
    (hAnchor : NativeAffineRootAnchor a c₀ r₀ p)
    {z : ℂ} (hz : z.im = 0)
    (hRel : Tendsto (fun n ↦ (c₀ n-c₁ n)/(r₁ n:ℂ)) atTop (𝓝 z)) :
    let b n := compactSignedNeckCenter top p (c₀ n-(a n:ℂ))
    let out (t : ℝ) := v₁ (z+(t:ℂ))
    let child (t : ℝ) := v₀ (t:ℂ)
    Tendsto b atTop (𝓝 0) ∧ (∀ n, (b n).im = 0) ∧
    v₁ z ∈ (if top then hi else lo) ∧
    Tendsto out (𝓝[>] (0:ℝ)) (𝓝 (v₁ z)) ∧
    Tendsto child atTop (𝓝 T₀.payload.attachmentValue) ∧
    ∃ rParent > 0, ∃ rChild : ℝ,
      (∀ t ∈ Ioo (0:ℝ) rParent,
        Tendsto (fun n ↦ selectedBubbleWindowMap u σ a n
          (boundarySourceAffine top p (b n+(|r₁ n| *t:ℝ)))) atTop (𝓝 (out t))) ∧
      ∀ t ≥ rChild, Tendsto (fun n ↦ selectedBubbleWindowMap u σ a n
        (boundarySourceAffine top p (b n+(|r₀ n| *t:ℝ)))) atTop (𝓝 (child t)) := by
  let b n := compactSignedNeckCenter top p (c₀ n-(a n:ℂ))
  have hp := hS₀.literal_edge_root_coordinate hAnchor hE₀
  have hb₀ : Tendsto b atTop (𝓝 0) := compactSignedNeckCenter_tendsto top hAnchor.1
  have hCentre : ∀ᶠ n in atTop,
      LInv (boundarySourceAffine top p (b n))+(a n:ℂ) = c₀ n :=
    native_original_root_boundary_center_eq a hS₀ hE₀ hp
  have hEdge : ∀ᶠ n in atTop,
      (LInv (boundarySourceAffine top p (b n))+(a n:ℂ)).im = (c₁ n).im := by
    filter_upwards [hCentre,hS₀.literalEdge top hE₀,hS₁.literalEdge top hE₁] with n hn h₀ h₁
    exact (congrArg Complex.im hn).trans (h₀.trans h₁.symm)
  have hSign₀ : ∀ᶠ n in atTop, (if top then -|r₀ n| else |r₀ n|) = r₀ n := by
    filter_upwards [hS₀.signedEdge top hE₀] with n hn
    cases top
    · change 0 < r₀ n at hn
      change |r₀ n| = r₀ n
      exact abs_of_pos hn
    · change r₀ n < 0 at hn
      change -|r₀ n| = r₀ n
      rw [abs_of_neg hn,neg_neg]
  have hSign₁ : ∀ᶠ n in atTop, (if top then -|r₁ n| else |r₁ n|) = r₁ n := by
    filter_upwards [hS₁.signedEdge top hE₁] with n hn
    cases top
    · change 0 < r₁ n at hn
      change |r₁ n| = r₁ n
      exact abs_of_pos hn
    · change r₁ n < 0 at hn
      change -|r₁ n| = r₁ n
      rw [abs_of_neg hn,neg_neg]
  have hr₁ : ∀ᶠ n in atTop, r₁ n ≠ 0 := by
    filter_upwards [hS₁.signedEdge top hE₁] with n hn
    cases top
    · exact ne_of_gt hn
    · exact ne_of_lt hn
  have hRel' : Tendsto (fun n ↦ (LInv (boundarySourceAffine top p (b n))+
      (a n:ℂ)-c₁ n)/(r₁ n:ℂ)) atTop (𝓝 z) := by
    refine hRel.congr' ?_
    filter_upwards [hCentre] with n hn
    rw [hn]
  obtain ⟨hMem,hPar,rParent,hrPar,hOut⟩ :=
    packed_boundary_parent_signed_ray_to_filled_mark T₁ hp a hM₁ hEdge hr₁ hSign₁ hz hRel'
  obtain ⟨hChild,rChild,hIn⟩ := packed_boundary_child_signed_ray_to_infinity T₀ hM₀ top a hCentre hSign₀
  exact ⟨hb₀,fun n ↦ compactSignedNeckCenter_real _ _ _,hMem,hPar,hChild,
    rParent,hrPar,rChild,hOut,hIn⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_packed_disc_same_edge_actual_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_packed_disc_same_edge_actual_rays

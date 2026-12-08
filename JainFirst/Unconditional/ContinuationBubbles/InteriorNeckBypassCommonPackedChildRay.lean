module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonParentClock
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonSign
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalReadback

/-! The existing child mark of the actual packed interior sphere. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {D' : ContinuationData form} {p : ℝ × ℝ} {lo hi K : Set M}
  {v : ℂ → M} {c d : ℕ → ℂ} {ρ r : ℕ → ℝ} {Z : Finset ℂ}

local notation "L" => Complex.equivRealProdCLM

/-- A positive physical width of an actual packed sphere reads from
its true signed chart on the selected clock. The mark at infinity is
that sphere's existing mark, including for a negative signed scale. -/
theorem packed_interior_child_abs_ray_to_infinity
    (T : FrozenPayloadOnChart D' p lo hi K v (univ : Set ℂ))
    (h : NativePhysicalAffineMapReadback u σ c r v univ Z)
    (s : ℕ → ℝ) {χ : ℝ} (hχ : χ = 1 ∨ χ = -1)
    (hSign : ∀ᶠ n in atTop, |r n| = χ*r n) :
    Tendsto (fun t : ℝ ↦ v ((χ*t : ℝ) : ℂ)) atTop (𝓝 T.payload.attachmentValue) ∧
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (L (c n-(s n : ℂ)+((|r n| * R : ℝ) : ℂ))))
        atTop (𝓝 (v ((χ*R : ℝ) : ℂ))) := by
  have hInf : Tendsto v (cocompact ℂ) (𝓝 T.payload.attachmentValue) := by
    have hMark := T.mark
    have hD := T.domain
    generalize hb : T.payload = payload at hMark hD ⊢
    cases payload with
    | sphere s hn hp => exact hMark
    | disc top hp d hn ha =>
      have hN : (-Complex.I) ∈ boundaryHalfPlane := by
        change (univ : Set ℂ) = boundaryHalfPlane at hD
        rw [← hD]
        exact mem_univ _
      change 0 ≤ (-Complex.I).im at hN
      norm_num at hN
  have hVals := h.values
  simp only [← Set.compl_eq_univ_sdiff] at hVals
  obtain ⟨hAt,R₀,hRay⟩ := native_plane_abs_width_real_ray_to_existing_mark
    (u := fun n ↦ stripMap (u (σ n)).map ∘ L) (c := c) (r := r) hχ hSign hVals hInf
  exact ⟨hAt,R₀,fun R hR ↦ native_original_width_ray_read_at_selected_clock s (hRay R hR)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_interior_child_abs_ray_to_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_interior_child_abs_ray_to_infinity

module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLevelOuterAnnulus
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootRayPair

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootChildRays

/-! The two original root rays and the retained filled-level outer
annulus share one strict refinement. The original signed scale, packed
child map and filled strip value are unchanged. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {D' : ContinuationData form} {q : R2} {lo hi : Set M}
  {v : ℂ → M} {F : Finset ℂ} {c : ℕ → ℂ} {r : ℕ → ℝ}

/-- The selected signed boundary first-root endpoints on one further
original sequence. Time still means the literal prior ordered level
shift; the signed centre and positive width come from the already packed
chart. A common strict refinement makes the original widths nonzero and retains the outer annulus. -/
theorem NativeSelectedBubbleWindows.exists_original_cylindrical_disc_root_ray_pair_with_annulus
    {a : ℕ → ℝ} {K : Set M} {δ : ℝ} {Z : Finset R2} {w₀ w : R2 → M}
    (hW : NativeSelectedBubbleWindows u σ a δ K Z w₀)
    {lo₀ hi₀ : ℝ → Set M}
    (fill : NativePunctureRemovalOutcome D' lo₀ hi₀ K Z w₀ w)
    (hqZ : q ∈ Z) (top : Bool)
    (hAnchor : NativeAffineRootAnchor a c r q)
    (hShape : NativePhysicalChartShape c r HP) (hEdge : hShape.edge = some top)
    (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (T : FrozenPayloadOnChart D' q lo hi K v HP)
    (hMap : NativePhysicalAffineMapReadback u σ c r v HP F) :
    let b := fun n ↦ compactSignedNeckCenter top q (c n - (a n : ℂ))
    ∃ (τ : ℕ → ℕ) (ρ hole : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, 0 < hole n) ∧ Tendsto hole atTop (𝓝 0) ∧
      Tendsto (fun n ↦ hole n / ρ n) atTop (𝓝 0) ∧
      (∀ n, 0 < |r (τ n)|) ∧ Tendsto (fun n ↦ |r (τ n)|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ |r (τ n)| / ρ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (c (τ n)-(a (τ n):ℂ)) (LInv q)/ρ n) atTop (𝓝 0) ∧
      Tendsto (b ∘ τ) atTop (𝓝 0) ∧ (∀ n, (b (τ n)).im = 0) ∧
      OriginalCylindricalRootRayPair u (σ ∘ τ) (a ∘ τ)
        (fun n t ↦ boundarySourceAffine top q (b (τ n) + (ρ n*t : ℝ)))
        (fun n t ↦ boundarySourceAffine top q (b (τ n) + (|r (τ n)| *t : ℝ)))
        K (w q) T.payload.attachmentValue (fun t ↦ v (t : ℂ)) ∧
      ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (x : ℕ → ℂ),
        Tendsto x atTop (𝓝 (LInv q)) →
        (∀ᶠ n in atTop, x n ∈ StripCompactness.complexStrip) →
        (∀ᶠ n in atTop, hole (ν n) ≤ dist (x n) (LInv q)) →
        Tendsto (fun n ↦ Floer.stripMap (u (σ (τ (ν n)))).map
          (L (x n) + (a (τ (ν n)),0))) atTop (𝓝 (w q)) := by
  dsimp only
  obtain ⟨ν,hν,hνNZ⟩ := extraction_forall_of_eventually (fun _ : ℕ ↦ hr)
  let c₀ (n : ℕ) := c n - (a n : ℂ)
  have hc : ∀ᶠ n in atTop, c₀ n ∈ StripCompactness.complexStrip :=
    hShape.eventually_local_center_in_strip a hr
  have hq := hShape.literal_edge_root_coordinate hAnchor hEdge
  obtain ⟨κ,ρ,hole,hκ,hστ,hρ,hρ₀,hHole,hHole₀,hHoleRatio,_,hB,hReal,hCentre,hClearance,hRat,hK,hOut,hOuter⟩ :=
    (hW.refine hν).exists_filled_root_level_boundary_outer_neck_annulus fill hqZ top hq
      (hAnchor.1.comp hν.tendsto_atTop) (hν.tendsto_atTop.eventually hc)
      (fun _ : Unit ↦ r ∘ ν) (fun _ ↦ hAnchor.2.comp hν.tendsto_atTop)
  let τ := ν ∘ κ
  have hτ : StrictMono τ := hν.comp hκ
  have htNZ (n : ℕ) : 0 < |r (τ n)| := abs_pos.2 (hνNZ (κ n))
  have hr₀ : Tendsto (fun n ↦ |r (τ n)|) atTop (𝓝 0) := by
    simpa only [abs_zero,Function.comp_apply] using (hAnchor.2.comp hτ.tendsto_atTop).abs
  have hCentreRaw : Tendsto (fun n ↦
      dist (c (τ n)-(a (τ n):ℂ)) (LInv q)/ρ n) atTop (𝓝 0) := by
    have hSum := hClearance.add hCentre
    rw [add_zero] at hSum
    refine squeeze_zero (fun n ↦ div_nonneg dist_nonneg (hρ n).le) ?_ hSum
    intro n
    exact (div_le_div_of_nonneg_right
      (dist_triangle (c (τ n)-(a (τ n):ℂ))
        (compactRootLocalAnchor (some top) (c (τ n)-(a (τ n):ℂ))) (LInv q))
      (hρ n).le).trans_eq (add_div _ _ _)
  obtain ⟨hCK,hYK,hEnd,hIn⟩ := packed_original_root_disc_child_ray T (hMap.refine hτ)
    (a ∘ τ) (hShape.refine hτ) hEdge hq
  refine ⟨τ,ρ,hole,hτ,hστ,hρ,hρ₀,hHole,hHole₀,hHoleRatio,htNZ,hr₀,hRat (),hCentreRaw,hB,hReal,
    ⟨hK,hCK,hYK,hEnd,hOut,hIn⟩,?_⟩
  simpa only [τ,Function.comp_apply] using hOuter

/-- At the interior original root, a common strict sign selection
converts positive physical widths into the correct actual signed plane
coordinate. The old centre and packed mark are never moved. -/
theorem NativeSelectedBubbleWindows.exists_original_cylindrical_sphere_root_ray_pair_with_annulus
    {a : ℕ → ℝ} {K : Set M} {δ : ℝ} {Z : Finset R2} {w₀ w : R2 → M}
    (hW : NativeSelectedBubbleWindows u σ a δ K Z w₀)
    {lo₀ hi₀ : ℝ → Set M}
    (fill : NativePunctureRemovalOutcome D' lo₀ hi₀ K Z w₀ w)
    (hqZ : q ∈ Z)
    (hAnchor : NativeAffineRootAnchor a c r q)
    (hShape : NativePhysicalChartShape c r (univ : Set ℂ)) (hr : ∀ᶠ n in atTop, r n ≠ 0)
    (T : FrozenPayloadOnChart D' q lo hi K v (univ : Set ℂ))
    (hMap : NativePhysicalAffineMapReadback u σ c r v univ F) :
    let z := fun n ↦ c n - (a n : ℂ)
    ∃ (τ : ℕ → ℕ) (ρ hole : ℕ → ℝ) (χ : ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (χ = 1 ∨ χ = -1) ∧ (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, 0 < hole n) ∧ Tendsto hole atTop (𝓝 0) ∧
      Tendsto (fun n ↦ hole n / ρ n) atTop (𝓝 0) ∧
      (∀ n, 0 < |r (τ n)|) ∧ Tendsto (fun n ↦ |r (τ n)|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ |r (τ n)| / ρ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (c (τ n)-(a (τ n):ℂ)) (LInv q)/ρ n) atTop (𝓝 0) ∧
      Tendsto (z ∘ τ) atTop (𝓝 (LInv q)) ∧
      OriginalCylindricalRootRayPair u (σ ∘ τ) (a ∘ τ)
        (fun n t ↦ L (z (τ n) + (ρ n*t : ℝ)))
        (fun n t ↦ L (z (τ n) + (|r (τ n)| *t : ℝ))) K
        (w q) T.payload.attachmentValue (fun t ↦ v ((χ*t : ℝ) : ℂ)) ∧
      ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (x : ℕ → ℂ),
        Tendsto x atTop (𝓝 (LInv q)) →
        (∀ᶠ n in atTop, x n ∈ StripCompactness.complexStrip) →
        (∀ᶠ n in atTop, hole (ν n) ≤ dist (x n) (LInv q)) →
        Tendsto (fun n ↦ Floer.stripMap (u (σ (τ (ν n)))).map
          (L (x n) + (a (τ (ν n)),0))) atTop (𝓝 (w q)) := by
  dsimp only
  obtain ⟨ν,χ,hν,_,hχ,hSign⟩ := exists_common_native_plane_scale_orientation hW.strict
    (fun _ : Unit ↦ r) (fun _ ↦ hr)
  obtain ⟨η,hη,hηNZ⟩ := extraction_forall_of_eventually
    (fun _ : ℕ ↦ hν.tendsto_atTop.eventually hr)
  let ξ := ν ∘ η
  have hξ : StrictMono ξ := hν.comp hη
  let z (n : ℕ) := c n - (a n : ℂ)
  have hzS : ∀ᶠ n in atTop, z n ∈ StripCompactness.complexStrip :=
    hShape.eventually_local_center_in_strip a hr
  obtain ⟨κ,ρ,hole,hκ,hστ,hρ,hρ₀,hHole,hHole₀,hHoleRatio,_,hCentre,_hClearance,hRat,hK,_,hOut,hOuter⟩ :=
    (hW.refine hξ).exists_filled_root_level_outer_neck_annulus fill hqZ none
      (fun _ h ↦ by cases h) (hAnchor.1.comp hξ.tendsto_atTop) (hξ.tendsto_atTop.eventually hzS)
      (fun _ : Unit ↦ r ∘ ξ) (fun _ ↦ hAnchor.2.comp hξ.tendsto_atTop)
  let τ := ξ ∘ κ
  have hτ : StrictMono τ := hξ.comp hκ
  have htNZ (n : ℕ) : 0 < |r (τ n)| := abs_pos.2 (hηNZ (κ n))
  have hr₀ : Tendsto (fun n ↦ |r (τ n)|) atTop (𝓝 0) := by
    simpa only [abs_zero,Function.comp_apply] using (hAnchor.2.comp hτ.tendsto_atTop).abs
  have hCentreRaw : Tendsto (fun n ↦
      dist (c (τ n)-(a (τ n):ℂ)) (LInv q)/ρ n) atTop (𝓝 0) := by
    simpa only [τ,Function.comp_apply,compactRootLocalAnchor] using hCentre
  have hSign' : ∀ᶠ n in atTop, |r (τ n)| = (χ ()) * r (τ n) :=
    (hη.comp hκ).tendsto_atTop.eventually (hSign ())
  obtain ⟨hCK,hYK,hEnd,hIn⟩ := packed_original_root_sphere_child_ray T (hMap.refine hτ)
    (a ∘ τ) (hχ ()) hSign'
  refine ⟨τ,ρ,hole,χ (),hτ,hστ,hχ (),hρ,hρ₀,hHole,hHole₀,hHoleRatio,htNZ,hr₀,hRat (),hCentreRaw,
    hAnchor.1.comp hτ.tendsto_atTop,⟨hK,hCK,hYK,hEnd,?_,hIn⟩,?_⟩
  · intro t ht
    simpa only [selectedBubbleWindowMap_eq,Function.comp_apply,compactRootLocalAnchor,τ,
      Option.getD_none,Bool.false_eq_true,ite_false] using hOut t ht
  · simpa only [τ,Function.comp_apply] using hOuter

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_disc_root_ray_pair_with_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_disc_root_ray_pair_with_annulus

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_sphere_root_ray_pair_with_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_sphere_root_ray_pair_with_annulus

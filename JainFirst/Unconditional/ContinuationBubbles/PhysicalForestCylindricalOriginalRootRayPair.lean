module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootChildRays

/-! The two ray limits on the *same* original moving-cylinder refinement.
This is the endpoint input only: it neither asserts a clean annulus nor
identifies the endpoints. -/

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

/-- The outer endpoint is the actual filled ordered level. The inner
endpoint is the selected chart map on its large real ray; only its own
compactified mark is used. Neither claim includes small residual mass. -/
structure OriginalCylindricalRootRayPair
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (a : ℕ → ℝ)
    (Qout Qin : ℕ → ℝ → R2) (K : Set M) (x y : M) (child : ℝ → M) : Prop where
  outer_mem : x ∈ K
  inner_mem : MapsTo child univ K
  mark_mem : y ∈ K
  mark_limit : Tendsto child atTop (𝓝 y)
  outer : ∀ t ∈ Ioc (0 : ℝ) 1, Tendsto (fun n ↦ selectedBubbleWindowMap u σ a n (Qout n t))
    atTop (𝓝 x)
  inner : ∃ B : ℝ, ∀ t ≥ B, Tendsto (fun n ↦ selectedBubbleWindowMap u σ a n (Qin n t))
    atTop (𝓝 (child t))

/-- The selected signed boundary first-root endpoints on one further
original sequence. Time still means the literal prior ordered level
shift; the signed centre and positive width come from the already packed
chart. Only the finite initial indices with zero widths are dropped. -/
theorem NativeSelectedBubbleWindows.exists_original_cylindrical_disc_root_ray_pair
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
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, 0 < |r (τ n)|) ∧ Tendsto (fun n ↦ |r (τ n)|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ |r (τ n)| / ρ n) atTop (𝓝 0) ∧
      Tendsto (b ∘ τ) atTop (𝓝 0) ∧ (∀ n, (b (τ n)).im = 0) ∧
      OriginalCylindricalRootRayPair u (σ ∘ τ) (a ∘ τ)
        (fun n t ↦ boundarySourceAffine top q (b (τ n) + (ρ n*t : ℝ)))
        (fun n t ↦ boundarySourceAffine top q (b (τ n) + (|r (τ n)| *t : ℝ)))
        K (w q) T.payload.attachmentValue (fun t ↦ v (t : ℂ)) := by
  dsimp only
  obtain ⟨ν,hν,hνNZ⟩ := extraction_forall_of_eventually (fun _ : ℕ ↦ hr)
  let c₀ (n : ℕ) := c n - (a n : ℂ)
  have hc : ∀ᶠ n in atTop, c₀ n ∈ StripCompactness.complexStrip :=
    hShape.eventually_local_center_in_strip a hr
  have hq := hShape.literal_edge_root_coordinate hAnchor hEdge
  obtain ⟨κ,ρ,hκ,hστ,hρ,hρ₀,_,hB,hReal,_,_,hRat,hK,hOut⟩ :=
    (hW.refine hν).exists_filled_root_level_boundary_outer_neck_ray fill hqZ top hq
      (hAnchor.1.comp hν.tendsto_atTop) (hν.tendsto_atTop.eventually hc)
      (fun _ : Unit ↦ r ∘ ν) (fun _ ↦ hAnchor.2.comp hν.tendsto_atTop)
  let τ := ν ∘ κ
  have hτ : StrictMono τ := hν.comp hκ
  have htNZ (n : ℕ) : 0 < |r (τ n)| := abs_pos.2 (hνNZ (κ n))
  have hr₀ : Tendsto (fun n ↦ |r (τ n)|) atTop (𝓝 0) := by
    simpa only [abs_zero,Function.comp_apply] using (hAnchor.2.comp hτ.tendsto_atTop).abs
  obtain ⟨hCK,hYK,hEnd,hIn⟩ := packed_original_root_disc_child_ray T (hMap.refine hτ)
    (a ∘ τ) (hShape.refine hτ) hEdge hq
  exact ⟨τ,ρ,hτ,hστ,hρ,hρ₀,htNZ,hr₀,hRat (),hB,hReal,⟨hK,hCK,hYK,hEnd,hOut,hIn⟩⟩

/-- At the interior original root, a common strict sign selection
converts positive physical widths into the correct actual signed plane
coordinate. The old centre and packed mark are never moved. -/
theorem NativeSelectedBubbleWindows.exists_original_cylindrical_sphere_root_ray_pair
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
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ) (χ : ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (χ = 1 ∨ χ = -1) ∧ (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, 0 < |r (τ n)|) ∧ Tendsto (fun n ↦ |r (τ n)|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ |r (τ n)| / ρ n) atTop (𝓝 0) ∧
      Tendsto (z ∘ τ) atTop (𝓝 (LInv q)) ∧
      OriginalCylindricalRootRayPair u (σ ∘ τ) (a ∘ τ)
        (fun n t ↦ L (z (τ n) + (ρ n*t : ℝ)))
        (fun n t ↦ L (z (τ n) + (|r (τ n)| *t : ℝ))) K
        (w q) T.payload.attachmentValue (fun t ↦ v ((χ*t : ℝ) : ℂ)) := by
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
  obtain ⟨κ,ρ,hκ,hστ,hρ,hρ₀,_,_,_,hRat,hK,_,hOut⟩ :=
    (hW.refine hξ).exists_filled_root_level_outer_neck_ray fill hqZ none
      (fun _ h ↦ by cases h) (hAnchor.1.comp hξ.tendsto_atTop) (hξ.tendsto_atTop.eventually hzS)
      (fun _ : Unit ↦ r ∘ ξ) (fun _ ↦ hAnchor.2.comp hξ.tendsto_atTop)
  let τ := ξ ∘ κ
  have hτ : StrictMono τ := hξ.comp hκ
  have htNZ (n : ℕ) : 0 < |r (τ n)| := abs_pos.2 (hηNZ (κ n))
  have hr₀ : Tendsto (fun n ↦ |r (τ n)|) atTop (𝓝 0) := by
    simpa only [abs_zero,Function.comp_apply] using (hAnchor.2.comp hτ.tendsto_atTop).abs
  have hSign' : ∀ᶠ n in atTop, |r (τ n)| = (χ ()) * r (τ n) :=
    (hη.comp hκ).tendsto_atTop.eventually (hSign ())
  obtain ⟨hCK,hYK,hEnd,hIn⟩ := packed_original_root_sphere_child_ray T (hMap.refine hτ)
    (a ∘ τ) (hχ ()) hSign'
  refine ⟨τ,ρ,χ (),hτ,hστ,hχ (),hρ,hρ₀,htNZ,hr₀,hRat (),hAnchor.1.comp hτ.tendsto_atTop,
    ⟨hK,hCK,hYK,hEnd,?_,hIn⟩⟩
  intro t ht
  simpa only [selectedBubbleWindowMap_eq,Function.comp_apply,compactRootLocalAnchor,τ,
    Option.getD_none,Bool.false_eq_true,ite_false] using hOut t ht

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_disc_root_ray_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_disc_root_ray_pair

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_sphere_root_ray_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_sphere_root_ray_pair

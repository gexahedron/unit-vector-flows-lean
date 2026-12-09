module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedGeometry
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootRayPair
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedInterior

/-! The finite bands of a true moving first root keep the actual paired
filled-level and packed-chart rays. The shared clock is explicit down
to the original physical strip indices. -/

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
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D D' : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {η : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u η N} {inner : Fin N}
  {a : ℕ → ℝ} {q : R2} {K lo hi : Set M} {lo₀ hi₀ : ℝ → Set M}
  {δ : ℝ} {Z : Finset R2} {v₀ w : R2 → M} {v : ℂ → M} {F : Finset ℂ}

/-- First select the actual positive rays; then order all old occupied
widths and separate their compact tests on that *same* original clock.
The final data retains both selected end maps, the accepted inner mark,
and literal old anchors and scales. -/
structure OriginalMovingRootOrderedTelescope (P : PhysicalAffinePacking u η N) (inner : Fin N)
    (a : ℕ → ℝ) (A : ℂ → R2) (c : ℕ → ℂ) (K : Set M) (x y : M) (child : ℝ → M) where
  preselect : ℕ → ℕ
  prestrict : StrictMono preselect
  outer : ℕ → ℝ
  bands : OriginalMovingRootOrderedBands (P.refineOriginal preselect prestrict) inner
    (fun n ↦ |P.scale inner (preselect n)|) outer
  rays : OriginalCylindricalRootRayPair u
    (P.subsequence ∘ preselect ∘ bands.select) (a ∘ preselect ∘ bands.select)
    (fun n t ↦ A (c (preselect (bands.select n)) + (bands.width (Fin.last bands.m) n*t:ℝ)))
    (fun n t ↦ A (c (preselect (bands.select n)) + (bands.width 0 n*t:ℝ))) K x y child

theorem OriginalCylindricalRootRayPair.refine_original_clock
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {Qout Qin : ℕ → ℝ → R2} {K : Set M} {x y : M} {child : ℝ → M}
    (h : OriginalCylindricalRootRayPair u σ a Qout Qin K x y child)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    OriginalCylindricalRootRayPair u (σ ∘ τ) (a ∘ τ) (Qout ∘ τ) (Qin ∘ τ) K x y child := by
  refine ⟨h.outer_mem,h.inner_mem,h.mark_mem,h.mark_limit,
    (fun t ht ↦ (h.outer t ht).comp hτ.tendsto_atTop),?_⟩
  obtain ⟨b,hb⟩ := h.inner
  exact ⟨b,fun t ht ↦ (hb t ht).comp hτ.tendsto_atTop⟩

private theorem original_moving_root_telescope_from_rays
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (hε : ∀ n, 0 < |P.scale inner (τ n)|)
    (hε₀ : Tendsto (fun n ↦ |P.scale inner (τ n)|) atTop (𝓝 0))
    (hRatio : RadialBelow (fun n ↦ |P.scale inner (τ n)|) ρ)
    {A : ℂ → R2} {c : ℕ → ℂ} {x y : M} {child : ℝ → M}
    (hRays : OriginalCylindricalRootRayPair u (P.subsequence ∘ τ) (a ∘ τ)
      (fun n t ↦ A (c (τ n)+(ρ n*t:ℝ)))
      (fun n t ↦ A (c (τ n)+(|P.scale inner (τ n)| * t:ℝ))) K x y child) :
    ∃ B : OriginalMovingRootOrderedTelescope P inner a A c K x y child, B.preselect = τ := by
  let P' := P.refineOriginal τ hτ
  have hRoot' : ¬∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  obtain ⟨B⟩ := P'.exists_original_moving_root_ordered_bands inner hRoot' hε hρ hε₀ hρ₀
    (Eventually.of_forall fun _ ↦ rfl) hRatio
  refine ⟨⟨τ,hτ,ρ,B,?_⟩,rfl⟩
  rw [B.first,B.last]
  exact hRays.refine_original_clock B.strict

/-- The selected original interior root telescope, with all ordered
native compact tests and adjacent clean-lens geometry. The true outer
ball, not a resampled compact model, is eventually in the open strip. -/
theorem NativeSelectedBubbleWindows.exists_original_cylindrical_sphere_root_ordered_telescope
    (hW : NativeSelectedBubbleWindows u P.subsequence a δ K Z v₀)
    (fill : NativePunctureRemovalOutcome D' lo₀ hi₀ K Z v₀ w)
    (hqZ : q ∈ Z) (hqI : q ∈ openStrip)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hAnchor : NativeAffineRootAnchor a (P.center inner) (P.scale inner) q)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) (univ : Set ℂ))
    (T : FrozenPayloadOnChart D' q lo hi K v univ)
    (hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner) v univ F) :
    let c := fun n ↦ P.center inner n-(a n:ℂ)
    ∃ χ : ℝ, (χ = 1 ∨ χ = -1) ∧
      ∃ B : OriginalMovingRootOrderedTelescope P inner a L c K (w q) T.payload.attachmentValue
          (fun t ↦ v ((χ*t:ℝ):ℂ)),
      Tendsto (c ∘ B.preselect ∘ B.bands.select) atTop (𝓝 (LInv q)) ∧
      ∀ᶠ n in atTop, ball (c (B.preselect (B.bands.select n))) (B.bands.width (Fin.last B.bands.m) n) ⊆ OpenC := by
  dsimp only
  obtain ⟨τ,ρ,χ,hτ,_,hχ,hρ,hρ₀,hε,hε₀,hSep,hCentre,hRays⟩ :=
    hW.exists_original_cylindrical_sphere_root_ray_pair fill hqZ hAnchor hShape (P.scale_nonzero inner) T hMap
  obtain ⟨V,hV⟩ := original_moving_root_telescope_from_rays (a := a) (A := L)
    (c := fun n ↦ P.center inner n-(a n:ℂ)) hRoot hτ hρ hρ₀ hε hε₀ hSep hRays
  have hc : Tendsto ((fun n ↦ P.center inner n-(a n:ℂ)) ∘ V.preselect ∘ V.bands.select)
      atTop (𝓝 (LInv q)) := (hAnchor.1.comp (V.prestrict.comp V.bands.strict).tendsto_atTop)
  exact ⟨χ,hχ,V,hc,compact_original_shrinking_interior_ball_eventually_clear hqI hc
    (V.bands.width_zero (Fin.last V.bands.m))⟩

/-- The actual signed first disc keeps its fixed upper/lower source
chart, the first packed normalized ray and the literal projected real
centre. Every width is on the physical orbit and same original shift. -/
theorem NativeSelectedBubbleWindows.exists_original_cylindrical_disc_root_ordered_telescope
    (hW : NativeSelectedBubbleWindows u P.subsequence a δ K Z v₀)
    (fill : NativePunctureRemovalOutcome D' lo₀ hi₀ K Z v₀ w)
    (hqZ : q ∈ Z) (top : Bool)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hAnchor : NativeAffineRootAnchor a (P.center inner) (P.scale inner) q)
    (hShape : NativePhysicalChartShape (P.center inner) (P.scale inner) HP)
    (hEdge : hShape.edge = some top)
    (T : FrozenPayloadOnChart D' q lo hi K v HP)
    (hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner) v HP F) :
    let c := fun n ↦ compactSignedNeckCenter top q (P.center inner n-(a n:ℂ))
    ∃ B : OriginalMovingRootOrderedTelescope P inner a (boundarySourceAffine top q) c
        K (w q) T.payload.attachmentValue (fun t ↦ v (t:ℂ)),
      Tendsto (c ∘ B.preselect ∘ B.bands.select) atTop (𝓝 0) ∧
      ∀ n, (c (B.preselect (B.bands.select n))).im = 0 := by
  dsimp only
  obtain ⟨τ,ρ,hτ,_,hρ,hρ₀,hε,hε₀,hSep,hc,hReal,hRays⟩ :=
    hW.exists_original_cylindrical_disc_root_ray_pair fill hqZ top hAnchor hShape hEdge
      (P.scale_nonzero inner) T hMap
  obtain ⟨V,hV⟩ := original_moving_root_telescope_from_rays (a := a) (A := boundarySourceAffine top q)
    (c := fun n ↦ compactSignedNeckCenter top q (P.center inner n-(a n:ℂ)))
    hRoot hτ hρ hρ₀ hε hε₀ hSep hRays
  let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner n-(a n:ℂ))
  have hc' : Tendsto (c ∘ V.preselect) atTop (𝓝 0) := hV.symm ▸ hc
  have hr' : ∀ n, (c (V.preselect n)).im = 0 := hV.symm ▸ hReal
  exact ⟨V,hc'.comp V.bands.strict.tendsto_atTop,fun n ↦ hr' (V.bands.select n)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalCylindricalRootRayPair.refine_original_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalCylindricalRootRayPair.refine_original_clock

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_sphere_root_ordered_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_sphere_root_ordered_telescope

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_disc_root_ordered_telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_cylindrical_disc_root_ordered_telescope

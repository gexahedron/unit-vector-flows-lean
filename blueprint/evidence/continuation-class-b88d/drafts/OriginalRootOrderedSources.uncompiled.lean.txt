module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootRayAnnulus
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedRays

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedGeometry
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootRayPair
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedInterior

/-! Actual ordered first-root telescopes retain the exact old-chart point
sources and the selected filled-level annulus. Every witness uses the
same original packing and explicit composed clock. -/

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


private theorem original_moving_root_telescope_from_rays_with_sources
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) (hε : ∀ n, 0 < |P.scale inner (τ n)|)
    (hε₀ : Tendsto (fun n ↦ |P.scale inner (τ n)|) atTop (𝓝 0))
    (hRatio : RadialBelow (fun n ↦ |P.scale inner (τ n)|) ρ)
    {A : ℂ → R2} {c : ℕ → ℂ} {x y : M} {child : ℝ → M}
    (hRays : OriginalCylindricalRootRayPair u (P.subsequence ∘ τ) (a ∘ τ)
      (fun n t ↦ A (c (τ n)+(ρ n*t:ℝ)))
      (fun n t ↦ A (c (τ n)+(|P.scale inner (τ n)| * t:ℝ))) K x y child) :
    ∃ (B : OriginalMovingRootOrderedTelescope P inner a A c K x y child)
      (points : InteriorNeckMiddleIndex B.bands.m → Fin N → Option ℂ),
      B.preselect = τ ∧ B.outer = ρ ∧
      (∀ i j, IntermediateLensOldChart
        (P.center inner ∘ B.preselect ∘ B.bands.select)
        (P.center j ∘ B.preselect ∘ B.bands.select)
        (B.bands.width i.1) (P.scale j ∘ B.preselect ∘ B.bands.select)
        (P.attachment j) (points i j)) ∧
      (∀ i z, z ∈ B.bands.F i ↔ z = 0 ∨ ∃ j, points i j = some z) := by
  let P' := P.refineOriginal τ hτ
  have hRoot' : ¬∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  obtain ⟨B,points,hSources,hF⟩ := P'.exists_original_moving_root_ordered_bands_with_sources
    inner hRoot' hε hρ hε₀ hρ₀ (Eventually.of_forall fun _ ↦ rfl) hRatio
  refine ⟨⟨τ,hτ,ρ,B,?_⟩,points,rfl,rfl,hSources,hF⟩
  rw [B.first,B.last]
  exact hRays.refine_original_clock B.strict

/-- The actual interior root telescope, exact occupied point sources,
and original filled-level outer annulus share the same selector. -/
theorem NativeSelectedBubbleWindows.exists_original_sphere_root_telescope_with_sources_and_annulus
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
      ∃ (B : OriginalMovingRootOrderedTelescope P inner a L c K (w q) T.payload.attachmentValue
          (fun t ↦ v ((χ*t:ℝ):ℂ)))
        (points : InteriorNeckMiddleIndex B.bands.m → Fin N → Option ℂ)
        (hole : ℕ → ℝ),
      Tendsto (c ∘ B.preselect ∘ B.bands.select) atTop (𝓝 (LInv q)) ∧
      (∀ᶠ n in atTop, ball (c (B.preselect (B.bands.select n)))
        (B.bands.width (Fin.last B.bands.m) n) ⊆ OpenC) ∧
      (∀ i j, IntermediateLensOldChart
        (P.center inner ∘ B.preselect ∘ B.bands.select)
        (P.center j ∘ B.preselect ∘ B.bands.select)
        (B.bands.width i.1) (P.scale j ∘ B.preselect ∘ B.bands.select)
        (P.attachment j) (points i j)) ∧
      (∀ i z, z ∈ B.bands.F i ↔ z = 0 ∨ ∃ j, points i j = some z) ∧
      (∀ n, 0 < hole n) ∧ Tendsto hole atTop (𝓝 0) ∧
      Tendsto (fun n ↦ hole n / B.bands.width (Fin.last B.bands.m) n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist
        (P.center inner (B.preselect (B.bands.select n))-(a (B.preselect (B.bands.select n)):ℂ))
        (LInv q)/B.bands.width (Fin.last B.bands.m) n) atTop (𝓝 0) ∧
      ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (x : ℕ → ℂ),
        Tendsto x atTop (𝓝 (LInv q)) →
        (∀ᶠ n in atTop, x n ∈ StripCompactness.complexStrip) →
        (∀ᶠ n in atTop, hole (ν n) ≤ dist (x n) (LInv q)) →
        Tendsto (fun n ↦ Floer.stripMap
          (u (P.subsequence (B.preselect (B.bands.select (ν n))))).map
          (L (x n) + (a (B.preselect (B.bands.select (ν n))),0))) atTop (𝓝 (w q)) := by
  dsimp only
  obtain ⟨τ,ρ,hole,χ,hτ,_,hχ,hρ,hρ₀,hHole,hHole₀,hHoleRatio,hε,hε₀,hSep,hCentreRaw,_hCentre,hRays,hOuter⟩ :=
    hW.exists_original_cylindrical_sphere_root_ray_pair_with_annulus fill hqZ hAnchor hShape
      (P.scale_nonzero inner) T hMap
  obtain ⟨V,points,hV,hVOuter,hSources,hF⟩ := original_moving_root_telescope_from_rays_with_sources
    (a := a) (A := L) (c := fun n ↦ P.center inner n-(a n:ℂ))
    hRoot hτ hρ hρ₀ hε hε₀ hSep hRays
  have hc : Tendsto ((fun n ↦ P.center inner n-(a n:ℂ)) ∘ V.preselect ∘ V.bands.select)
      atTop (𝓝 (LInv q)) :=
    hAnchor.1.comp (V.prestrict.comp V.bands.strict).tendsto_atTop
  have hCentreRate : Tendsto (fun n ↦ dist
      (P.center inner (V.preselect (V.bands.select n))-(a (V.preselect (V.bands.select n)):ℂ))
      (LInv q)/V.bands.width (Fin.last V.bands.m) n) atTop (𝓝 0) := by
    have hC0 : Tendsto (fun n ↦
        dist (P.center inner (V.preselect n)-(a (V.preselect n):ℂ)) (LInv q)/V.outer n)
        atTop (𝓝 0) := by
      rw [hV,hVOuter]
      exact hCentreRaw
    simpa only [V.bands.last,Function.comp_apply] using hC0.comp V.bands.strict.tendsto_atTop
  have hRatio : Tendsto (fun n ↦ hole (V.bands.select n) /
      V.bands.width (Fin.last V.bands.m) n) atTop (𝓝 0) := by
    simpa only [V.bands.last,hVOuter,Function.comp_apply] using
      hHoleRatio.comp V.bands.strict.tendsto_atTop
  refine ⟨χ,hχ,V,points,hole ∘ V.bands.select,hc,
    compact_original_shrinking_interior_ball_eventually_clear hqI hc
      (V.bands.width_zero (Fin.last V.bands.m)),hSources,hF,
    (fun n ↦ hHole (V.bands.select n)),hHole₀.comp V.bands.strict.tendsto_atTop,hRatio,hCentreRate,?_⟩
  intro ν hν x hx hxS hOutside
  have h := hOuter (V.bands.select ∘ ν) (V.bands.strict.comp hν) x hx hxS hOutside
  simpa only [hV,Function.comp_apply] using h

/-- The actual signed disc root retains the original occupied sources and
filled-level annulus, including the literal upper/lower source chart. -/
theorem NativeSelectedBubbleWindows.exists_original_disc_root_telescope_with_sources_and_annulus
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
    ∃ (B : OriginalMovingRootOrderedTelescope P inner a (boundarySourceAffine top q) c
        K (w q) T.payload.attachmentValue (fun t ↦ v (t:ℂ)))
      (points : InteriorNeckMiddleIndex B.bands.m → Fin N → Option ℂ)
      (hole : ℕ → ℝ),
      Tendsto (c ∘ B.preselect ∘ B.bands.select) atTop (𝓝 0) ∧
      (∀ n, (c (B.preselect (B.bands.select n))).im = 0) ∧
      (∀ i j, IntermediateLensOldChart
        (P.center inner ∘ B.preselect ∘ B.bands.select)
        (P.center j ∘ B.preselect ∘ B.bands.select)
        (B.bands.width i.1) (P.scale j ∘ B.preselect ∘ B.bands.select)
        (P.attachment j) (points i j)) ∧
      (∀ i z, z ∈ B.bands.F i ↔ z = 0 ∨ ∃ j, points i j = some z) ∧
      (∀ n, 0 < hole n) ∧ Tendsto hole atTop (𝓝 0) ∧
      Tendsto (fun n ↦ hole n / B.bands.width (Fin.last B.bands.m) n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist
        (P.center inner (B.preselect (B.bands.select n))-(a (B.preselect (B.bands.select n)):ℂ))
        (LInv q)/B.bands.width (Fin.last B.bands.m) n) atTop (𝓝 0) ∧
      ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (x : ℕ → ℂ),
        Tendsto x atTop (𝓝 (LInv q)) →
        (∀ᶠ n in atTop, x n ∈ StripCompactness.complexStrip) →
        (∀ᶠ n in atTop, hole (ν n) ≤ dist (x n) (LInv q)) →
        Tendsto (fun n ↦ Floer.stripMap
          (u (P.subsequence (B.preselect (B.bands.select (ν n))))).map
          (L (x n) + (a (B.preselect (B.bands.select (ν n))),0))) atTop (𝓝 (w q)) := by
  dsimp only
  obtain ⟨τ,ρ,hole,hτ,_,hρ,hρ₀,hHole,hHole₀,hHoleRatio,hε,hε₀,hSep,hCentreRaw,hc,hReal,hRays,hOuter⟩ :=
    hW.exists_original_cylindrical_disc_root_ray_pair_with_annulus fill hqZ top hAnchor hShape
      hEdge (P.scale_nonzero inner) T hMap
  obtain ⟨V,points,hV,hVOuter,hSources,hF⟩ := original_moving_root_telescope_from_rays_with_sources
    (a := a) (A := boundarySourceAffine top q)
    (c := fun n ↦ compactSignedNeckCenter top q (P.center inner n-(a n:ℂ)))
    hRoot hτ hρ hρ₀ hε hε₀ hSep hRays
  let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner n-(a n:ℂ))
  have hc' : Tendsto (c ∘ V.preselect) atTop (𝓝 0) := hV.symm ▸ hc
  have hr' : ∀ n, (c (V.preselect n)).im = 0 := hV.symm ▸ hReal
  have hCentreRate : Tendsto (fun n ↦ dist
      (P.center inner (V.preselect (V.bands.select n))-(a (V.preselect (V.bands.select n)):ℂ))
      (LInv q)/V.bands.width (Fin.last V.bands.m) n) atTop (𝓝 0) := by
    have hC0 : Tendsto (fun n ↦
        dist (P.center inner (V.preselect n)-(a (V.preselect n):ℂ)) (LInv q)/V.outer n)
        atTop (𝓝 0) := by
      rw [hV,hVOuter]
      exact hCentreRaw
    simpa only [V.bands.last,Function.comp_apply] using hC0.comp V.bands.strict.tendsto_atTop
  have hRatio : Tendsto (fun n ↦ hole (V.bands.select n) /
      V.bands.width (Fin.last V.bands.m) n) atTop (𝓝 0) := by
    simpa only [V.bands.last,hVOuter,Function.comp_apply] using
      hHoleRatio.comp V.bands.strict.tendsto_atTop
  refine ⟨V,points,hole ∘ V.bands.select,hc'.comp V.bands.strict.tendsto_atTop,
    (fun n ↦ hr' (V.bands.select n)),hSources,hF,(fun n ↦ hHole (V.bands.select n)),
    hHole₀.comp V.bands.strict.tendsto_atTop,hRatio,hCentreRate,?_⟩
  intro ν hν x hx hxS hOutside
  have h := hOuter (V.bands.select ∘ ν) (V.bands.strict.comp hν) x hx hxS hOutside
  simpa only [hV,Function.comp_apply] using h

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_sphere_root_telescope_with_sources_and_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_sphere_root_telescope_with_sources_and_annulus

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_disc_root_telescope_with_sources_and_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_original_disc_root_telescope_with_sources_and_annulus

module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalRefinedPlaneProbe
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedInteriorDiscRays
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedSupportReadback

/-! Actual compact plane-parent and interior disc-parent junctions.

The existing native ray producers apply to the same compact packing:
their hypotheses concern the original ordered levels and physical maps.
After retaining one original readout packet, the full growing circular cut
supplies both endpoint rates for every later nearest probe. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "Ω" => sphereProductForm (Dart E)
local notation "L" => Complex.equivRealProdCLM

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
  (A : CompactActualForestPacking W)

local notation "P" => A.packing

/-- A genuine sphere attached to its original nearest sphere parent has
one clock controlling every full circular-cut exterior probe. Actual rays,
clearance and mass are constructed from the supplied compact packing. -/
theorem CompactActualForestPacking.exists_plane_parent_junction_clock
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots)
    (hNearest : NativeForestNearestRows Forest)
    (inner parent : Fin A.size) {site : ℂ}
    (hParent : Forest.parent inner = some (parent,site))
    (hPlane : (A.actual.shapes.shape inner).edge = none)
    (hParentPlane : (A.actual.shapes.shape parent).edge = none) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono ((P).subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ (probe n-(P).center parent (sel (τ n)))/
          ((P).scale parent (sel (τ n)):ℂ)) atTop (𝓝 site) →
        (∀ᶠ n in atTop,rad n*|(P).scale inner (sel (τ n))| ≤
          ContinuationLevelClass.interiorPhysicalRadius
            ((P).center inner (sel (τ n))).re ((P).center inner (sel (τ n))).im (L (probe n))) →
        (∀ j,Forest.parent j = some (parent,site) → ∀ᶠ n in atTop,
          dist (probe n) ((P).center inner (sel (τ n))) ≤
            dist (probe n) ((P).center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u ((P).subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 ((P).map parent site)) := by
  have hOrder (i j : Fin (W.length+1)) (hij : i < j) :
      Tendsto (fun n ↦ W.ordered.centre j (A.τ n)-W.ordered.centre i (A.τ n))
        atTop atTop :=
    (W.ordered.divergence i j hij).comp A.strict.tendsto_atTop
  have hNear := hNearest.nearest inner parent site hParent
  have hAt := (Forest.parent_site hParent).2.2.2.1
  obtain ⟨_hRoot,_hSite,_hDomain,ν,hν,_hOriginal,hρ,hρ₀,hRatio,hClear,⟨hRays⟩⟩ :=
    physical_cylindrical_nearest_packed_planes_native_rays
      A.payload A.retains A.actual hOrder W.site_injective
      inner parent hNear hPlane hParentPlane hAt
  obtain ⟨ψ,hψ,hOrig,hProbe⟩ :=
    A.exists_refined_plane_nearest_probe_clock F b W hB Forest hNearest
      inner parent hParent ν hν (fun n ↦ |(P).scale parent (ν n)|)
      hρ hρ₀ hRatio ⟨1,Eventually.of_forall fun _ ↦ by rw [one_mul]⟩ hClear hRays
  let sel := ν ∘ ψ
  have hSel : StrictMono sel := hν.comp hψ
  refine ⟨sel,hSel,hOrig,?_⟩
  intro τ hτ probe rad hRad hProbeAt hOutside hClosest
  have hRates := original_plane_probe_endpoint_ratios_from_growing_cuts
    P Forest hParent (sel ∘ τ) (hSel.comp hτ) rad hRad probe hProbeAt hOutside
  exact hProbe τ hτ probe hRates.1 hRates.2.1 hRates.2.2 hClosest

/-- The positive-height sphere-to-disc case uses the actual signed parent
scale and one quarter of its normalized attachment height. Both endpoint
rates follow from the full circular cut and original parent coordinate;
no outer-rate or new geometric readback is assumed. -/
theorem CompactActualForestPacking.exists_interior_disc_parent_junction_clock
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots)
    (hNearest : NativeForestNearestRows Forest)
    (inner parent : Fin A.size) {site : ℂ}
    (hParent : Forest.parent inner = some (parent,site))
    (hPlane : (A.actual.shapes.shape inner).edge = none)
    {top : Bool} (hParentDisc : (A.actual.shapes.shape parent).edge = some top)
    (hHeight : 0 < site.im) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono ((P).subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ (probe n-(P).center parent (sel (τ n)))/
          ((P).scale parent (sel (τ n)):ℂ)) atTop (𝓝 site) →
        (∀ᶠ n in atTop,rad n*|(P).scale inner (sel (τ n))| ≤
          ContinuationLevelClass.interiorPhysicalRadius
            ((P).center inner (sel (τ n))).re ((P).center inner (sel (τ n))).im (L (probe n))) →
        (∀ j,Forest.parent j = some (parent,site) → ∀ᶠ n in atTop,
          dist (probe n) ((P).center inner (sel (τ n))) ≤
            dist (probe n) ((P).center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u ((P).subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 ((P).map parent site)) := by
  have hOrder (i j : Fin (W.length+1)) (hij : i < j) :
      Tendsto (fun n ↦ W.ordered.centre j (A.τ n)-W.ordered.centre i (A.τ n))
        atTop atTop :=
    (W.ordered.divergence i j hij).comp A.strict.tendsto_atTop
  have hNear := hNearest.nearest inner parent site hParent
  have hAt := (Forest.parent_site hParent).2.2.2.1
  obtain ⟨_hRoot,_hSite,_hDomain,ν,hν,_hOriginal,hρ,hρ₀,hRatio,hClear,⟨hRays⟩⟩ :=
    physical_cylindrical_nearest_packed_interior_disc_native_rays
      A.payload A.retains A.actual hOrder W.site_injective
      inner parent hNear hPlane hParentDisc hHeight hAt
  obtain ⟨ψ,hψ,hOrig,hProbe⟩ :=
    A.exists_refined_plane_nearest_probe_clock F b W hB Forest hNearest
      inner parent hParent ν hν (fun n ↦ (site.im/4)*|(P).scale parent (ν n)|)
      hρ hρ₀ hRatio ⟨site.im/4,Eventually.of_forall fun _ ↦ le_rfl⟩ hClear hRays
  let sel := ν ∘ ψ
  have hSel : StrictMono sel := hν.comp hψ
  refine ⟨sel,hSel,hOrig,?_⟩
  intro τ hτ probe rad hRad hProbeAt hOutside hClosest
  have hRates := original_plane_probe_endpoint_ratios_from_growing_cuts
    P Forest hParent (sel ∘ τ) (hSel.comp hτ) rad hRad probe hProbeAt hOutside
  have hHigh : RadialBelow
      (fun n ↦ dist (probe n) ((P).center inner (sel (τ n))))
      (fun n ↦ (site.im/4)*|(P).scale parent (sel (τ n))|) := by
    have h := hRates.2.2.div_const (site.im/4)
    rw [zero_div] at h
    refine h.congr fun n ↦ ?_
    change (dist (probe n) ((P).center inner (sel (τ n)))/
      |(P).scale parent (sel (τ n))|)/(site.im/4) =
        dist (probe n) ((P).center inner (sel (τ n)))/
          ((site.im/4)*|(P).scale parent (sel (τ n))|)
    rw [div_div,mul_comm (|(P).scale parent (sel (τ n))|) (site.im/4)]
  exact hProbe τ hτ probe hRates.1 hRates.2.1 hHigh hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_plane_parent_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_plane_parent_junction_clock

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_interior_disc_parent_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_interior_disc_parent_junction_clock

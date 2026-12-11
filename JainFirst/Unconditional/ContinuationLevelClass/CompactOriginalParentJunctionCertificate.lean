module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAllSiteExtraction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalParentDomainExteriorJunction

/-! Original compact parent-domain junctions on one supplied clock.
This certificate contains only original-map limits outside all literal
direct-child cuts at the same attachment. It has no completed-state,
modified-map, image-bound or class-conservation field. Actual geometric
producers construct it before the finite continuous-cut induction. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StripCompactness ContinuationLevelClass StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E : Type} [Fintype E]
  {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  {W : CompactForestLevelReadback Pminus Pplus u δc δe B χ}

namespace CompactActualForestPacking

variable (A : CompactActualForestPacking W)
  {β : Type} {roots : β → NativeBubbleRootDatum (sphereProductForm (Dart E))}

/-- Every represented original parent site is controlled outside every
direct child's full growing circle or signed rectangle. The probe lies
in the original native parent domain; physical strip containment follows
from the actual shape in the geometric producer. -/
abbrev ParentExteriorJunctions
    (forest : MatchedNativeBubbleForest A.packing roots) (σ : ℕ → ℕ) : Prop :=
  ∀ (parent : Fin A.size) (q : ℂ),
    (∃ child,forest.parent child = some (parent,q)) →
  ∀ (τ : ℕ → ℕ),StrictMono τ →
  ∀ (z : ℕ → ℂ) (rad : Fin A.size → ℕ → ℝ),
    Tendsto z atTop (𝓝 q) →
    (∀ᶠ n in atTop,z n ∈ A.packing.domain parent) →
    (∀ child,forest.parent child = some (parent,q) →
      Tendsto (rad child) atTop atTop) →
    (∀ child,forest.parent child = some (parent,q) →
      Tendsto (fun n ↦ rad child n*|A.packing.scale child (σ (τ n))|/
        |A.packing.scale parent (σ (τ n))|) atTop (𝓝 0)) →
    let physical (n : ℕ) := planeRescale (A.packing.center parent (σ (τ n)))
      (A.packing.scale parent (σ (τ n))) (z n)
    (∀ child,forest.parent child = some (parent,q) → ∀ᶠ n in atTop,
      match (A.actual.shapes.shape child).edge with
      | none => rad child n*|A.packing.scale child (σ (τ n))| ≤
          interiorPhysicalRadius (A.packing.center child (σ (τ n))).re
            (A.packing.center child (σ (τ n))).im (L (physical n))
      | some top => (stripParameter (physical n).re,chordParameter (physical n).im) ∈
          if top then nativeUpperDiscExterior (A.packing.center child (σ (τ n))).re
            |A.packing.scale child (σ (τ n))| (rad child n)
          else nativeLowerDiscExterior (A.packing.center child (σ (τ n))).re
            |A.packing.scale child (σ (τ n))| (rad child n)) →
    Tendsto (fun n ↦ stripMap
      (u (A.packing.subsequence (σ (τ n)))).map (L (physical n)))
      atTop (𝓝 (A.packing.map parent q))

/-- Later strict selection preserves the exact original parent/site
and all direct-child tests. -/
theorem ParentExteriorJunctions.refine
    {forest : MatchedNativeBubbleForest A.packing roots} {σ : ℕ → ℕ}
    (h : A.ParentExteriorJunctions forest σ) (ν : ℕ → ℕ) (hν : StrictMono ν) :
    A.ParentExteriorJunctions forest (σ ∘ ν) := by
  intro parent q hSite τ hτ z rad hAt hDomain hGrow hSlow _physical hOutside
  exact h parent q hSite (ν ∘ τ) (hν.comp hτ) z rad
    hAt hDomain hGrow hSlow hOutside

end CompactActualForestPacking
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.ParentExteriorJunctions

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.ParentExteriorJunctions.refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.ParentExteriorJunctions.refine

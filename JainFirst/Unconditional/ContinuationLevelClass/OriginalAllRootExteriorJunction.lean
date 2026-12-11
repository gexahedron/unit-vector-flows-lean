module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonRootJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLabelNearest
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction

/-! All original level sites outside all their original root cuts.

The actual extraction already represents every selected level/site label.
A finite nearest choice within that exact label is compared against every
original root by ordered-level separation. The common root-junction clock
then removes this internal nearest choice and all its strict refinements.
The original level, site, maps, forest and filled values remain literal. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StripPrism EquationPassage ContinuationCentralEquationPassage ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10700000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "Ends" => (fun _ : Bool ↦ Aret)
local notation "SignedLower" => (fun plus : Bool ↦ Lret (if plus then chordFinish else chordStart))
local notation "Upper" => (fun _ : Bool ↦ Uret)
local notation "Carrier" => (fun _ : Bool ↦ Bret)

variable {K : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward}
  {c : HilbertParameters}
  {i : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {o : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {u : ℕ → ContinuationStrip (K.family.data c)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward) (fun _ ↦ (NativeInterface.V2.BraneData.support (upperBrane edge hR s))) i.val o.val}
  {δc δe B χ : ℝ}

namespace CylindricalBubbleAllSiteExtraction

variable {hQ W s p b}
  {A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ}
  (X : CylindricalBubbleAllSiteExtraction hQ W s p b A)

local notation "P" => X.chosen
local notation "Forest" => X.trees.forest

/-- Preserve any supplied strict original clock while controlling every
selected level/site outside all full root cuts at its exact label.
The initial clock may already carry all bubble-parent junctions. -/
theorem exists_all_site_root_exterior_junction_clock_after
    (hB : ∀ n,(u n).energy ≤ B)
    (hNearest : NativeForestNearestRows X.trees.forest)
    (initial : ℕ → ℕ) (hInitial : StrictMono initial) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono ((P).packing.subsequence ∘ (initial ∘ sel)) ∧
      ∀ root : A.Site,∀ (τ : ℕ → ℕ),StrictMono τ →
      ∀ (probe : ℕ → ℂ) (rad : Fin (P).size → ℕ → ℝ),
        (∀ inner,(Forest).parent inner = none → (P).payload.root inner = root →
          Tendsto (rad inner) atTop atTop) →
        (∀ inner,(Forest).parent inner = none → (P).payload.root inner = root →
          Tendsto (fun n ↦ rad inner n*|(P).packing.scale inner (initial (sel (τ n)))|)
            atTop (𝓝 0)) →
        Tendsto (fun n ↦ probe n-
          (A.ordered.centre root.1 ((P).τ ((P).retains.select (initial (sel (τ n))))):ℂ))
          atTop (𝓝 (LInv root.2.val)) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ inner,(Forest).parent inner = none → (P).payload.root inner = root →
          ∀ᶠ n in atTop,
          match ((P).actual.shapes.shape inner).edge with
          | none => rad inner n*|(P).packing.scale inner (initial (sel (τ n)))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                ((P).packing.center inner (initial (sel (τ n)))).re
                ((P).packing.center inner (initial (sel (τ n)))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior ((P).packing.center inner (initial (sel (τ n)))).re
                |(P).packing.scale inner (initial (sel (τ n)))| (rad inner n)
              else nativeLowerDiscExterior ((P).packing.center inner (initial (sel (τ n)))).re
                |(P).packing.scale inner (initial (sel (τ n)))| (rad inner n)) →
        Tendsto (fun n ↦ stripMap
          (u ((P).packing.subsequence (initial (sel (τ n))))).map (L (probe n)))
          atTop (𝓝 ((A.roots root).filledValue)) := by
  classical
  obtain ⟨extra,hExtra,hOriginal,hCommon⟩ :=
    (P).exists_common_original_root_junction_clock_after hB Forest hNearest initial hInitial
  let sel := initial ∘ extra
  have hSel : StrictMono sel := hInitial.comp hExtra
  refine ⟨extra,hExtra,hOriginal,?_⟩
  intro root τ hτ probe rad hRad hSlow hAt hStrip hOutside
  obtain ⟨_hSeed,hOrder,hUnique⟩ := (P).site_premises
  have hRepresented : ∃ inner,(Forest).parent inner = none ∧ (P).payload.root inner = root := by
    obtain ⟨inner,hInner,hLabel⟩ := X.trees.every_root root
    refine ⟨inner,hInner,?_⟩
    rw [X.root_exact] at hLabel
    exact hLabel
  by_contra hNot
  obtain ⟨U,hU,hBad⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hNot
  obtain ⟨ψ,hψ,hAvoid⟩ := extraction_of_frequently_atTop hBad
  let σ := sel ∘ (τ ∘ ψ)
  have hσ : StrictMono σ := hSel.comp (hτ.comp hψ)
  obtain ⟨inner,hInner,hLabel,ν,hν,hClosest⟩ :=
    (P).actual.shapes.anchors.exists_strict_nearest_root_at_label
      hOrder hUnique Forest root hRepresented σ hσ (probe ∘ ψ)
      (hAt.comp hψ.tendsto_atTop)
  let κ := ψ ∘ ν
  have hκ : StrictMono κ := hψ.comp hν
  have hAtInner : Tendsto (fun n ↦ probe (κ n)-
      (A.ordered.centre ((P).payload.root inner).1
        ((P).τ ((P).retains.select (sel (τ (κ n))))):ℂ))
      atTop (𝓝 (LInv ((P).payload.root inner).2.val)) := by
    rw [hLabel]
    simpa only [sel,Function.comp_def] using hAt.comp hκ.tendsto_atTop
  have hLimit := hCommon inner hInner (τ ∘ κ) (hτ.comp hκ)
    (probe ∘ κ) (rad inner ∘ κ)
    ((hRad inner hInner hLabel).comp hκ.tendsto_atTop)
    ((hSlow inner hInner hLabel).comp hκ.tendsto_atTop)
    hAtInner (hκ.tendsto_atTop.eventually hStrip)
    (hκ.tendsto_atTop.eventually (hOutside inner hInner hLabel))
    hClosest
  have hLimit' : Tendsto (fun n ↦ stripMap
      (u ((P).packing.subsequence (sel (τ (κ n))))).map (L (probe (κ n))))
      atTop (𝓝 ((A.roots root).filledValue)) := by
    simpa only [hLabel,sel,Function.comp_def] using hLimit
  obtain ⟨n,hn⟩ := (hLimit'.eventually_mem hU).exists
  exact hAvoid (ν n) hn

/-- The identity initial clock yields the original all-site statement. -/
theorem exists_all_site_root_exterior_junction_clock
    (hB : ∀ n,(u n).energy ≤ B)
    (hNearest : NativeForestNearestRows X.trees.forest) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono ((P).packing.subsequence ∘ sel) ∧
      ∀ root : A.Site,∀ (τ : ℕ → ℕ),StrictMono τ →
      ∀ (probe : ℕ → ℂ) (rad : Fin (P).size → ℕ → ℝ),
        (∀ inner,(Forest).parent inner = none → (P).payload.root inner = root →
          Tendsto (rad inner) atTop atTop) →
        (∀ inner,(Forest).parent inner = none → (P).payload.root inner = root →
          Tendsto (fun n ↦ rad inner n*|(P).packing.scale inner (sel (τ n))|)
            atTop (𝓝 0)) →
        Tendsto (fun n ↦ probe n-
          (A.ordered.centre root.1 ((P).τ ((P).retains.select (sel (τ n)))):ℂ))
          atTop (𝓝 (LInv root.2.val)) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ inner,(Forest).parent inner = none → (P).payload.root inner = root →
          ∀ᶠ n in atTop,
          match ((P).actual.shapes.shape inner).edge with
          | none => rad inner n*|(P).packing.scale inner (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                ((P).packing.center inner (sel (τ n))).re
                ((P).packing.center inner (sel (τ n))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior ((P).packing.center inner (sel (τ n))).re
                |(P).packing.scale inner (sel (τ n))| (rad inner n)
              else nativeLowerDiscExterior ((P).packing.center inner (sel (τ n))).re
                |(P).packing.scale inner (sel (τ n))| (rad inner n)) →
        Tendsto (fun n ↦ stripMap
          (u ((P).packing.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 ((A.roots root).filledValue)) := by
  exact X.exists_all_site_root_exterior_junction_clock_after hB hNearest id strictMono_id

end CylindricalBubbleAllSiteExtraction
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction.exists_all_site_root_exterior_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction.exists_all_site_root_exterior_junction_clock

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction.exists_all_site_root_exterior_junction_clock_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction.exists_all_site_root_exterior_junction_clock_after

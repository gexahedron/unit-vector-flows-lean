module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCommonRootJunction
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteFilledLevels
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootLabelNearest

/-! All compact original level sites outside their full root cuts.
The actual extraction represents every stored site. A nearest choice in
that site's exact original root family is compared with all roots by
ordered-level separation. It is internal to the proof; the output is the
state-independent RootExteriorJunctions certificate on one common clock. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E : Type} [Fintype E]
  {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)

/-- After any supplied strict original clock, all original compact
sites have the exact whole exterior-probe certificate. Every site's
actual roots participate with independent full slow-growing cuts. -/
theorem CompactOriginalAllSiteExtraction.exists_root_exterior_junctions_after
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n,(u n).energy ≤ B)
    (X : CompactOriginalAllSiteExtraction W)
    (hNearest : NativeForestNearestRows X.trees.forest)
    (initial : ℕ → ℕ) (hInitial : StrictMono initial) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧
      StrictMono (X.chosen.packing.subsequence ∘ (initial ∘ sel)) ∧
      X.RootExteriorJunctions (initial ∘ sel) := by
  classical
  let A := X.chosen
  let forest := X.trees.forest
  obtain ⟨extra,hExtra,hOriginal,hCommon⟩ :=
    CompactActualForestPacking.exists_common_root_junction_clock_after
      F b W A hL hU hB forest hNearest initial hInitial
  let sel := initial ∘ extra
  have hSel : StrictMono sel := hInitial.comp hExtra
  refine ⟨extra,hExtra,hOriginal,?_⟩
  intro root τ hτ probe rad hRad hSlow hAt hStrip hOutside
  have hOrder (i j : Fin (W.length+1)) (hij : i < j) :
      Tendsto (fun n ↦ W.ordered.centre j (A.τ n)-W.ordered.centre i (A.τ n))
        atTop atTop :=
    (W.ordered.divergence i j hij).comp A.strict.tendsto_atTop
  have hRepresented : ∃ inner,forest.parent inner = none ∧ A.payload.root inner = root := by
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
    A.actual.shapes.anchors.exists_strict_nearest_root_at_label
      hOrder W.site_injective forest root hRepresented σ hσ (probe ∘ ψ)
      (hAt.comp hψ.tendsto_atTop)
  let κ := ψ ∘ ν
  have hκ : StrictMono κ := hψ.comp hν
  have hAtInner : Tendsto (fun n ↦ probe (κ n)-
      (W.ordered.centre (A.payload.root inner).1
        (A.τ (A.retains.select (sel (τ (κ n))))):ℂ))
      atTop (𝓝 (LInv (A.payload.root inner).2.val)) := by
    rw [hLabel]
    simpa only [sel,Function.comp_def] using hAt.comp hκ.tendsto_atTop
  have hLimit := hCommon inner hInner (τ ∘ κ) (hτ.comp hκ)
    (probe ∘ κ) (rad inner ∘ κ)
    ((hRad inner hInner hLabel).comp hκ.tendsto_atTop)
    ((hSlow inner hInner hLabel).comp hκ.tendsto_atTop)
    hAtInner (hκ.tendsto_atTop.eventually hStrip)
    (hκ.tendsto_atTop.eventually (hOutside inner hInner hLabel))
    hClosest
  have hFilled : W.filled (A.payload.root inner).1 (A.payload.root inner).2.val =
      W.filled root.1 root.2.val := by
    cases hLabel
    rfl
  rw [hFilled] at hLimit
  have hLimit' : Tendsto (fun n ↦ stripMap
      (u (A.packing.subsequence (sel (τ (κ n))))).map (L (probe (κ n))))
      atTop (𝓝 (W.filled root.1 root.2.val)) := by
    simpa only [sel,Function.comp_def] using hLimit
  obtain ⟨n,hn⟩ := (hLimit'.eventually_mem hU).exists
  exact hAvoid (ν n) hn

/-- The identity starting clock yields the same all-site certificate. -/
theorem CompactOriginalAllSiteExtraction.exists_root_exterior_junctions
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    (hB : ∀ n,(u n).energy ≤ B)
    (X : CompactOriginalAllSiteExtraction W)
    (hNearest : NativeForestNearestRows X.trees.forest) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧
      StrictMono (X.chosen.packing.subsequence ∘ sel) ∧ X.RootExteriorJunctions sel := by
  exact CompactOriginalAllSiteExtraction.exists_root_exterior_junctions_after
    F b W hL hU hB X hNearest id strictMono_id

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_root_exterior_junctions_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_root_exterior_junctions_after

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_root_exterior_junctions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactOriginalAllSiteExtraction.exists_root_exterior_junctions

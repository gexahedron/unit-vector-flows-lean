module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneJunctionProbe

/-! Retain an actual compact plane packet after a supplied original refinement.

The initial refinement supplies geometric rays. The packet is selected once,
and every later probe is evaluated on the same original packing and forest.
Neither the original forest nor its source labels are replaced. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "L" => Complex.equivRealProdCLM
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {Pminus Pplus : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pminus Pplus) (b : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip (F.family.data b) (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {δc δe B χ : ℝ}
  (W : CompactForestLevelReadback Pminus Pplus u δc δe B χ)
  (A : CompactActualForestPacking W)

local notation "P" => A.packing

/-- Geometric rays on a supplied strict refinement produce one compact
readout packet. Its whole nearest-probe conclusion still refers to the
original forest, original maps and the literal composite source clock. -/
theorem CompactActualForestPacking.exists_refined_plane_nearest_probe_clock
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots)
    (hNearest : NativeForestNearestRows Forest)
    (inner parent : Fin A.size) {site : ℂ}
    (hParent : Forest.parent inner = some (parent,site))
    (ν : ℕ → ℕ) (hν : StrictMono ν)
    (ρ : ℕ → ℝ) (hρ : ∀ᶠ n in atTop,0 < ρ n)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : RadialBelow (fun n ↦ |(P).scale inner (ν n)|) ρ)
    (hCap : ∃ U : ℝ,∀ᶠ n in atTop,ρ n ≤ U*|(P).scale parent (ν n)|)
    (hClear : let s := W.ordered.centre (A.payload.root inner).1 ∘ A.τ ∘ A.retains.select
      ∀ᶠ n in atTop,ball ((P).center inner (ν n)-(s (ν n):ℂ)) (ρ n) ⊆ OpenC)
    {x y : X}
    (hRays : let s := W.ordered.centre (A.payload.root inner).1 ∘ A.τ ∘ A.retains.select
      NativePackedPlaneInteriorRays (selectedBubbleWindowMap u ((P).subsequence ∘ ν) (s ∘ ν))
        (fun n ↦ (P).center inner (ν n)-(s (ν n):ℂ))
        (fun n ↦ |(P).scale inner (ν n)|) ρ univ x y) :
    ∃ ψ : ℕ → ℕ,StrictMono ψ ∧ StrictMono ((P).subsequence ∘ ν ∘ ψ) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ probe : ℕ → ℂ,
        (∀ᶠ n in atTop,0 < dist (probe n) ((P).center inner (ν (ψ (τ n))))) →
        RadialBelow (fun n ↦ |(P).scale inner (ν (ψ (τ n)))|)
          (fun n ↦ dist (probe n) ((P).center inner (ν (ψ (τ n))))) →
        RadialBelow (fun n ↦ dist (probe n) ((P).center inner (ν (ψ (τ n)))))
          (ρ ∘ ψ ∘ τ) →
        (∀ j,Forest.parent j = some (parent,site) → ∀ᶠ n in atTop,
          dist (probe n) ((P).center inner (ν (ψ (τ n)))) ≤
            dist (probe n) ((P).center j (ν (ψ (τ n))))) →
        Tendsto (fun n ↦ stripMap (u ((P).subsequence (ν (ψ (τ n))))).map (L (probe n)))
          atTop (𝓝 x) := by
  let root := A.payload.root inner
  let s := W.ordered.centre root.1 ∘ A.τ ∘ A.retains.select
  have hLocal := A.local_datum F b rfl root.1 root.2.val
  have hEnergy : ∀ᶠ n in atTop,(u ((P).subsequence n)).energy ≤ B :=
    Eventually.of_forall fun _ ↦ hB _
  have hMass := compact_actual_native_packed_plane_fixed_clean_mass
    A.gap A.payload A.retains A.maximal A.actual (show (0:ℝ) ≤ 1 by norm_num)
    (F.family.exact_negative b) (F.family.exact_positive b) inner hLocal hEnergy
  have hGraph := A.identity_graph_input F b rfl root.1 root.2.val
  have hc := (A.actual.shapes.anchors.anchor inner).1
  let Pν := (P).refineOriginal ν hν
  have hNearν := (immediateNativeAncestor_refineOriginal_iff P hν inner parent).2
    (hNearest.nearest inner parent site hParent)
  have hε₀ : Tendsto (fun n ↦ |Pν.scale inner n|) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ |(P).scale inner (ν n)|) atTop (𝓝 0)
    simpa only [Function.comp_def,abs_zero] using
      ((A.actual.shapes.anchors.anchor inner).2.comp hν.tendsto_atTop).abs
  have hHierarchy :
      (¬ ∃ j,NativeAffineParent Pν.center Pν.scale Pν.attachment inner j) ∨
      ∃ j,immediateNativeAncestor Pν inner j ∧
        ∃ U : ℝ,∀ᶠ n in atTop,ρ n ≤ U*|Pν.scale j n| :=
    Or.inr ⟨parent,hNearν,hCap⟩
  have hEmbed := compact_neck_euclidean_smoothEmbedding (E := E)
  obtain ⟨ψ,m,width,points,Z,hψ,hOrig,_hm,hw,hw₀,hRadial,hFirst,hLast,
      hSources,hZ,_hTests,hInner,hAncestor,hGap,hSites,hLens,Rmark,hMarks⟩ :=
    physical_packed_plane_original_readout_with_sources_of_native_clean_mass
      hΩ (W.datum root.1) Pν (s ∘ ν) inner (hMass.refine hν)
      isCompact_univ (hGraph.refineOriginalForPackedPlane hν)
      (fun _ ↦ mapsTo_univ _ _) hEmbed.isEmbedding hEmbed.isImmersion
      (hc.comp hν.tendsto_atTop) hρ hε₀ hρ₀ hRatio hHierarchy hClear hRays
  let sel := ν ∘ ψ
  have hSel : StrictMono sel := hν.comp hψ
  have hFirst' : width 0 = fun n ↦ |(P).scale inner (sel n)| := hFirst
  refine ⟨ψ,hψ,hOrig,?_⟩
  intro τ hτ probe hPositive hLow hHigh hClosest
  have hOuterCap : ∃ U : ℝ,∀ᶠ n in atTop,
      width (Fin.last m) n ≤ U*|(P).scale parent (sel n)| := by
    obtain ⟨U,hU⟩ := hCap
    refine ⟨U,?_⟩
    rw [hLast]
    exact hψ.tendsto_atTop.eventually hU
  have hLow' : RadialBelow (width 0 ∘ τ)
      (fun n ↦ dist (probe n) ((P).center inner (sel (τ n)))) := by
    rw [hFirst']
    exact hLow
  have hHigh' : RadialBelow
      (fun n ↦ dist (probe n) ((P).center inner (sel (τ n))))
      (width (Fin.last m) ∘ τ) := by
    rw [hLast]
    exact hHigh
  exact native_packed_plane_nearest_probe_limit_of_endpoint_ratios
    hΩ (W.datum root.1) P s inner parent hMass Forest hNearest hParent sel hSel
    isCompact_univ (hGraph.refineOriginalForPackedPlane hSel)
    (fun _ ↦ mapsTo_univ _ _)
    (isometry_id.prodMap (sphereProductInclusion_isometry (Dart E)))
    (compact_bubble_graph_embedding (E := E)).contMDiff
    hEmbed.isEmbedding hEmbed.isImmersion (hc.comp hSel.tendsto_atTop)
    width hw hw₀ hRadial hFirst' hOuterCap points Z hSources hZ hInner hAncestor
    hGap hSites hLens Rmark hMarks τ hτ probe hPositive hLow' hHigh' hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_refined_plane_nearest_probe_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_refined_plane_nearest_probe_clock

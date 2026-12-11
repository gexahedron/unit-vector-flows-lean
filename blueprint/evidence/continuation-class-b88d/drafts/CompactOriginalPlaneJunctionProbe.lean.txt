module

public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalGraphInput
public import JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalPlaneVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! Original compact plane junction probes from actual geometric rays.

The actual compact graph and maximality inputs discharge the generic plane
packet and probe theorems. One selected packet is fixed before all later
probes. Every direct child at the actual parent site participates in the
nearest comparison. The final corollary derives both endpoint ratios from
the full growing circular cut and the actual parent-coordinate limit. -/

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
local notation "R2" => (ℝ × ℝ)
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

/-- The actual compact graph and original mass bound construct one plane
packet controlling every later nearest probe between its endpoint scales.
The supplied outer rays and clearance are genuine geometric input; no
mass, image-smallness or intermediate readout assumption is added. -/
theorem CompactActualForestPacking.exists_plane_nearest_probe_clock
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots)
    (hNearest : NativeForestNearestRows Forest)
    (inner parent : Fin A.size) {site : ℂ}
    (hParent : Forest.parent inner = some (parent,site))
    (ρ : ℕ → ℝ) (hρ : ∀ᶠ n in atTop,0 < ρ n)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : RadialBelow (fun n ↦ |(P).scale inner n|) ρ)
    (hCap : ∃ U : ℝ,∀ᶠ n in atTop,ρ n ≤ U*|(P).scale parent n|)
    (hClear : let s := W.ordered.centre (A.payload.root inner).1 ∘ A.τ ∘ A.retains.select
      ∀ᶠ n in atTop,ball ((P).center inner n-(s n:ℂ)) (ρ n) ⊆ OpenC)
    {x y : X}
    (hRays : let s := W.ordered.centre (A.payload.root inner).1 ∘ A.τ ∘ A.retains.select
      NativePackedPlaneInteriorRays (selectedBubbleWindowMap u (P).subsequence s)
        (fun n ↦ (P).center inner n-(s n:ℂ)) (fun n ↦ |(P).scale inner n|) ρ univ x y) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono ((P).subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ probe : ℕ → ℂ,
        (∀ᶠ n in atTop,0 < dist (probe n) ((P).center inner (sel (τ n)))) →
        RadialBelow (fun n ↦ |(P).scale inner (sel (τ n))|)
          (fun n ↦ dist (probe n) ((P).center inner (sel (τ n)))) →
        RadialBelow (fun n ↦ dist (probe n) ((P).center inner (sel (τ n))))
          (ρ ∘ sel ∘ τ) →
        (∀ j,Forest.parent j = some (parent,site) → ∀ᶠ n in atTop,
          dist (probe n) ((P).center inner (sel (τ n))) ≤
            dist (probe n) ((P).center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u ((P).subsequence (sel (τ n)))).map (L (probe n)))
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
  have hε₀ : Tendsto (fun n ↦ |(P).scale inner n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (A.actual.shapes.anchors.anchor inner).2.abs
  have hHierarchy :
      (¬ ∃ j,NativeAffineParent (P).center (P).scale (P).attachment inner j) ∨
      ∃ j,immediateNativeAncestor P inner j ∧
        ∃ U : ℝ,∀ᶠ n in atTop,ρ n ≤ U*|(P).scale j n| :=
    Or.inr ⟨parent,hNearest.nearest inner parent site hParent,hCap⟩
  have hEmbed := compact_neck_euclidean_smoothEmbedding (E := E)
  obtain ⟨sel,m,width,points,Z,hSel,hOrig,_hm,hw,hw₀,hRadial,hFirst,hLast,
      hSources,hZ,_hTests,hInner,hAncestor,hGap,hSites,hLens,Rmark,hMarks⟩ :=
    physical_packed_plane_original_readout_with_sources_of_native_clean_mass
      hΩ (W.datum root.1) P s inner hMass isCompact_univ hGraph
      (fun _ ↦ mapsTo_univ _ _) hEmbed.isEmbedding hEmbed.isImmersion hc
      hρ hε₀ hρ₀ hRatio hHierarchy hClear hRays
  refine ⟨sel,hSel,hOrig,?_⟩
  intro τ hτ probe hPositive hLow hHigh hClosest
  have hOuterCap : ∃ U : ℝ,∀ᶠ n in atTop,
      width (Fin.last m) n ≤ U*|(P).scale parent (sel n)| := by
    obtain ⟨U,hU⟩ := hCap
    refine ⟨U,?_⟩
    rw [hLast]
    exact hSel.tendsto_atTop.eventually hU
  have hLow' : RadialBelow (width 0 ∘ τ)
      (fun n ↦ dist (probe n) ((P).center inner (sel (τ n)))) := by
    rw [hFirst]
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
    width hw hw₀ hRadial hFirst hOuterCap points Z hSources hZ hInner hAncestor
    hGap hSites hLens Rmark hMarks τ hτ probe hPositive hLow' hHigh' hClosest

/-- At an actual parent-scale outer ray, the full growing circular
exterior gives the required endpoint ratios. The conclusion controls the
literal original values, on the one clock chosen before all probes. -/
theorem CompactActualForestPacking.exists_plane_growing_cut_probe_clock
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots)
    (hNearest : NativeForestNearestRows Forest)
    (inner parent : Fin A.size) {site : ℂ}
    (hParent : Forest.parent inner = some (parent,site))
    (hClear : let s := W.ordered.centre (A.payload.root inner).1 ∘ A.τ ∘ A.retains.select
      ∀ᶠ n in atTop,ball ((P).center inner n-(s n:ℂ)) |(P).scale parent n| ⊆ OpenC)
    {x y : X}
    (hRays : let s := W.ordered.centre (A.payload.root inner).1 ∘ A.τ ∘ A.retains.select
      NativePackedPlaneInteriorRays (selectedBubbleWindowMap u (P).subsequence s)
        (fun n ↦ (P).center inner n-(s n:ℂ)) (fun n ↦ |(P).scale inner n|)
        (fun n ↦ |(P).scale parent n|) univ x y) :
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
          atTop (𝓝 x) := by
  have hNear := hNearest.nearest inner parent site hParent
  have hRatio : RadialBelow (fun n ↦ |(P).scale inner n|)
      (fun n ↦ |(P).scale parent n|) := by
    change Tendsto (fun n ↦ |(P).scale inner n|/|(P).scale parent n|) atTop (𝓝 0)
    simpa only [abs_div,abs_zero] using hNear.1.choose_spec.2.2.abs
  have hOuter₀ : Tendsto (fun n ↦ |(P).scale parent n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (A.actual.shapes.anchors.anchor parent).2.abs
  obtain ⟨sel,hSel,hOrig,hProbe⟩ :=
    A.exists_plane_nearest_probe_clock F b W hB Forest hNearest inner parent hParent
      (fun n ↦ |(P).scale parent n|)
      (((P).scale_nonzero parent).mono fun _ hn ↦ abs_pos.2 hn) hOuter₀ hRatio
      ⟨1,Eventually.of_forall fun _ ↦ by rw [one_mul]⟩ hClear hRays
  refine ⟨sel,hSel,hOrig,?_⟩
  intro τ hτ probe rad hRad hAt hOutside hClosest
  have hRatios := original_plane_probe_endpoint_ratios_from_growing_cuts
    P Forest hParent (sel ∘ τ) (hSel.comp hτ) rad hRad probe hAt hOutside
  exact hProbe τ hτ probe hRatios.1 hRatios.2.1 hRatios.2.2 hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_plane_nearest_probe_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_plane_nearest_probe_clock

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_plane_growing_cut_probe_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CompactActualForestPacking.exists_plane_growing_cut_probe_clock

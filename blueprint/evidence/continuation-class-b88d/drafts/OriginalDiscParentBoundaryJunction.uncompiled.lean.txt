module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscJunctionProbe
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscFenceSources
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscChainActual
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscChainMaximal
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscJunctionProbe
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! The actual same-edge disc junction chooses its packet internally.

The original nearest forest, actual maximal packing, true root geometry
and original child/parent rays produce one source-retaining ordered fence
record and its own readout. Every later exterior probe uses that same
packet, clock and literal parent value. No clean-mass or junction callback
is assumed. The slow-radius condition remains the actual geometric input. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.NativeInterface.V2 StripCompactness StripPrism

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 850000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "HP" => boundaryHalfPlane
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => (Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ)

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {ι : Type} {D' : ι → ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {p : ι → R2} {lo hi K : ι → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

/-- An actual boundary child and its same-edge disc parent have one
original selected junction clock, valid for every subsequent strict
probe refinement outside the full slow growing rectangular cut. -/
theorem cylindrical_actual_disc_parent_boundary_junction_from_slow_cuts
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (hOrder : ∀ i j,i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (inner parent : Fin N) (top : Bool)
    (hInner : (actual.shapes.shape inner).edge = some top)
    (hOuter : (actual.shapes.shape parent).edge = some top)
    {z : ℂ} (hz : z.im = 0)
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner))
      (K (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hParent : forest.parent inner = some (parent,z)) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦
          (rad n*|P.scale inner (sel (τ n))|)/|P.scale parent (sel (τ n))|)
          atTop (𝓝 0) →
        Tendsto (fun n ↦
          (probe n-P.center parent (sel (τ n)))/(P.scale parent (sel (τ n)):ℂ))
          atTop (𝓝 z) →
        (∀ᶠ n in atTop,probe n ∈ complexStrip) →
        (∀ᶠ n in atTop,(stripParameter (probe n).re,chordParameter (probe n).im) ∈
          if top then nativeUpperDiscExterior (P.center inner (sel (τ n))).re
            |P.scale inner (sel (τ n))| (rad n)
          else nativeLowerDiscExterior (P.center inner (sel (τ n))).re
            |P.scale inner (sel (τ n))| (rad n)) →
        (∀ j,forest.parent j = some (parent,z) → ∀ᶠ n in atTop,
          dist (probe n) (P.center inner (sel (τ n))) ≤
            dist (probe n) (P.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (P.map parent z)) := by
  classical
  let root := Q.root inner
  let shift := a (level root) ∘ R.select
  let q := p root
  have hNear := hNearest.nearest inner parent z hParent
  have hSite := forest.parent_site hParent
  have hRel := hSite.2.2.2.1
  have hRoot : Q.root parent = Q.root inner :=
    actual.shapes.anchors.root_eq_of_relative hOrder hUnique hRel hSite.2.2.2.2
  have hAnchorOut : NativeAffineRootAnchor shift (P.center parent) (P.scale parent) q := by
    simpa only [hRoot,root,shift,q] using actual.shapes.anchors.anchor parent
  have hq : q.2 = if top then 1 else 0 :=
    (actual.shapes.shape inner).literal_edge_root_coordinate
      (actual.shapes.anchors.anchor inner) hInner
  have hMass := cylindrical_packed_disc_fixed_clean_mass_of_actual_max g Q R hMax actual
    inner top hInner A.compact A.confined A.graph hB he.isEmbedding hei heg hegi A.smoothRead
    A.lowerLag A.upperLag A.lowerClosed A.upperClosed hClamp A.first
    (A.edgeLag top) (A.edgeClosed top) (A.edge_range top) (A.trace_closed_edge top hq)
    A.physicalRead A.trace_ball A.finish
  obtain ⟨C,points,hSources,hF⟩ :=
    P.exists_cylindrical_packed_disc_ordered_native_fences_with_sources
      inner parent hNear actual.shapes.shape top hInner hOuter q shift
      (actual.shapes.anchors.anchor inner) hAnchorOut
  have hSIn : P.domain inner = HP :=
    (actual.shapes.shape inner).domain_eq.trans (congrArg compactRootDomain hInner)
  have hSOut : P.domain parent = HP :=
    (actual.shapes.shape parent).domain_eq.trans (congrArg compactRootDomain hOuter)
  let Tin := Q.terminal inner
  have Tout : FrozenPayloadOnChart (D' root) q (lo root) (hi root) (K root)
      (P.map parent) (P.domain parent) := by
    simpa only [hRoot,root,q] using Q.terminal parent
  let Tin' : FrozenPayloadOnChart (D' root) q (lo root) (hi root) (K root) (P.map inner) HP :=
    ⟨Tin.payload,Tin.confined,hSIn.symm.trans Tin.domain,hSIn ▸ Tin.readback,
      hSIn ▸ Tin.area,Tin.mark⟩
  let Tout' : FrozenPayloadOnChart (D' root) q (lo root) (hi root) (K root) (P.map parent) HP :=
    ⟨Tout.payload,Tout.confined,hSOut.symm.trans Tout.domain,hSOut ▸ Tout.readback,
      hSOut ▸ Tout.area,Tout.mark⟩
  let SIn : NativePhysicalChartShape (P.center inner) (P.scale inner) HP :=
    ⟨(actual.shapes.shape inner).edge,hSIn.symm.trans (actual.shapes.shape inner).domain_eq,
      (actual.shapes.shape inner).planeClearance,(actual.shapes.shape inner).literalEdge,
      (actual.shapes.shape inner).signedEdge⟩
  let SOut : NativePhysicalChartShape (P.center parent) (P.scale parent) HP :=
    ⟨(actual.shapes.shape parent).edge,hSOut.symm.trans (actual.shapes.shape parent).domain_eq,
      (actual.shapes.shape parent).planeClearance,(actual.shapes.shape parent).literalEdge,
      (actual.shapes.shape parent).signedEdge⟩
  let centre (n : ℕ) := compactSignedNeckCenter top q (P.center inner n-(shift n:ℂ))
  let pRay (t : ℝ) := P.map parent (z+(t:ℂ))
  let cRay (t : ℝ) := P.map inner (t:ℂ)
  obtain ⟨hc,hcR,hxLabel,hParentRay,hChildRay,rParent,hrParent,rChild,hOut,hIn⟩ :=
    native_cylindrical_packed_disc_same_edge_actual_rays shift top Tin' Tout'
      (hSIn ▸ actual.maps inner) (hSOut ▸ actual.maps parent)
      SIn SOut hInner hOuter (actual.shapes.anchors.anchor inner) hz hRel
  obtain ⟨hPK,hCK,hx,hy⟩ := native_cylindrical_packed_disc_real_rays_confined Tin' Tout' hz
  have hT := C.strict.tendsto_atTop
  obtain ⟨hVoid,_hGap⟩ := C.clean_tests_and_rings hMass
  have hOut' (t : ℝ) (ht : t ∈ Ioo 0 rParent) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ C.select)
        (shift ∘ C.select) n (boundarySourceAffine top q
          (centre (C.select n)+(C.width (Fin.last C.m) n*t:ℝ))))
        atTop (𝓝 (pRay t)) := by
    refine ((hOut t ht).comp hT).congr' ?_
    filter_upwards [C.last_abs] with n hn
    simp only [selectedBubbleWindowMap_eq,Function.comp_def,centre,hn]
  have hIn' (t : ℝ) (ht : rChild ≤ t) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ C.select)
        (shift ∘ C.select) n (boundarySourceAffine top q
          (centre (C.select n)+(C.width 0 n*t:ℝ))))
        atTop (𝓝 (cRay t)) := by
    refine ((hIn t ht).comp hT).congr' ?_
    filter_upwards [C.first_abs] with n hn
    simp only [selectedBubbleWindowMap_eq,Function.comp_def,centre,hn]
  obtain ⟨κ,hκ,hOriginal,⟨Rmark⟩⟩ :=
    cylindrical_selected_boundary_ordered_readout_of_zero_clean_mass
      u (P.subsequence ∘ C.select) C.original_strict (shift ∘ C.select)
      (D' root) A.gauge A.first (A.edgeLag top) (A.edgeClosed top) top hq
      A.compact (fun n ↦ A.confined (C.select n)) (A.graph.refineOriginalForPackedPlane C.strict)
      (hT.eventually (A.trace_closed_edge top hq)) hx hy (A.frozen_edge top hq _ hxLabel)
      (hc.comp hT) (fun n ↦ hcR (C.select n)) C.positive C.width C.width_pos
      C.width_zero C.ordered C.F hVoid hPK hCK hParentRay hChildRay hrParent hOut' hIn'
  let sel := C.select ∘ κ
  have hSel : StrictMono sel := C.strict.comp hκ
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro τ hτ probe rad hRad hSlow hAt hStrip hOutside hClosest
  exact cylindrical_actual_packed_disc_nearest_probe_limit_from_growing_cuts
    g Q R hMax actual inner parent top hInner A.compact A.confined A.graph hB
    he.isEmbedding hei heg hegi A.smoothRead A.lowerLag A.upperLag A.lowerClosed A.upperClosed
    hClamp A.first A.horizontal A.vertical (A.edgeLag top) (A.edgeClosed top)
    (A.edge_range top) (A.trace_closed_edge top hq) A.physicalRead A.trace_ball A.finish
    C (κ ∘ τ) (hκ.comp hτ) forest hNearest hParent points hSources hF
    (refine_signed_readout Rmark hτ) probe rad hRad hSlow hAt hStrip hOutside hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_parent_boundary_junction_from_slow_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_parent_boundary_junction_from_slow_cuts

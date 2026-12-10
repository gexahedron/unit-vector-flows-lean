module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceParentMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideJunctionProbe
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalMixedNarrowChain
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroEndpoints
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroBands
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundaryActual
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorRefine
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! Original probes above the actual mixed clearance.

The actual parent-valued clearance readout supplies the inner wide ray.
The original filled parent supplies the outer ray. The actual maximal
packing supplies all clean tests, and the same finite signed packet
controls nearest probes strictly between these endpoints. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.NativeInterface.V2 StripCompactness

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

/-- Above clearance, the actual signed wide packet supplies a further
strict original probe refinement. The exact original forest is refined
with its root, bubble and parent functions retained; every nearest
comparison still ranges over all direct children at the same mark. -/
theorem cylindrical_actual_mixed_wide_nearest_probe_subsequence
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (inner parent : Fin N) {top : Bool}
    (hPlane : (actual.shapes.shape inner).edge = none)
    (hEdge : (actual.shapes.shape parent).edge = some top)
    {z : ℂ} (hz : z.im = 0)
    (hRoot : Q.root parent = Q.root inner)
    (Z : NativePackedMixedZeroSite P inner parent
      (a (level (Q.root inner)) ∘ R.select) (p (Q.root inner)) top z)
    (F : Finset ℂ) (hSigned : ∀ w, w ∈ F ↔ w ∈ HP ∧
      compactBoundaryPhysicalOffset top w+(if top then Complex.I else -Complex.I) ∈ Z.physical_excluded)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (hm : P.map parent z ∈ K (Q.root inner))
    (hUniform :
      let root := Q.root inner
      let shift := a (level root) ∘ R.select
      let q := p root
      TendstoLocallyUniformlyOn
        (fun n w ↦ selectedBubbleWindowMap u (P.subsequence ∘ (Z.select ∘ κ))
          (shift ∘ (Z.select ∘ κ)) n (boundarySourceAffine top q
            (planeRescale (compactSignedNeckCenter top q
              (P.center inner (Z.select (κ n))-(shift (Z.select (κ n)):ℂ)))
              (Z.clearance (Z.select (κ n))) w)))
        (fun _ ↦ P.map parent z) atTop (HP \ (F : Set ℂ)))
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
    (hParent : forest.parent inner = some (parent,z))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (probe : ℕ → ℂ)
    (hStrip : ∀ᶠ n in atTop,probe n ∈ complexStrip)
    (hPos : ∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (Z.select (κ (τ n)))))
    (hLow : RadialBelow (fun n ↦ Z.clearance (Z.select (κ (τ n))))
      (fun n ↦ dist (probe n) (P.center inner (Z.select (κ (τ n))))))
    (hHigh : RadialBelow
      (fun n ↦ dist (probe n) (P.center inner (Z.select (κ (τ n)))))
      (fun n ↦ |P.scale parent (Z.select (κ (τ n)))|))
    (hClosest : ∀ j,forest.parent j = some (parent,z) → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (Z.select (κ (τ n)))) ≤
        dist (probe n) (P.center j (Z.select (κ (τ n))))) :
    ∃ ν : ℕ → ℕ,StrictMono ν ∧
      Tendsto (fun n ↦ stripMap (u ((P.subsequence ∘ Z.select ∘ κ ∘ τ ∘ ν) n)).map
        (L (probe (ν n)))) atTop (𝓝 (P.map parent z)) := by
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let c n := P.center inner n-(shift n:ℂ)
  have hcEq (n : ℕ) : c n = Z.center n := by
    change P.center inner n-(shift n:ℂ) = _
    rw [Z.center_eq n]
    abel
  have hc : Tendsto c atTop (𝓝 (LInv q)) := Z.anchored.congr fun n ↦ (hcEq n).symm
  have hClear : ∀ᶠ n in atTop,Z.clearance n = cylindricalSphereClearance top (c n) := by
    simpa only [hcEq] using Z.literal_clearance
  have hSubset : (F : Set ℂ) ⊆ (Z.signed_excluded : Set ℂ) := by
    intro w hw
    by_contra hOff
    have hRaw := (hSigned w).1 hw
    exact Z.signed_off w ⟨hRaw.1,hOff⟩ hRaw.2
  have hVal : ∀ w ∈ HP \ (Z.signed_excluded : Set ℂ),
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ (Z.select ∘ κ))
        (shift ∘ (Z.select ∘ κ)) n (boundarySourceAffine top q
          (planeRescale (compactSignedNeckCenter top q (c (Z.select (κ n))))
            (Z.clearance (Z.select (κ n))) w))) atTop (𝓝 (P.map parent z)) := by
    intro w hw
    exact hUniform.tendsto_at ⟨hw.1,fun hF ↦ hw.2 (hSubset hF)⟩
  let σ₀ := Z.select ∘ (κ ∘ τ)
  have hσ₀ : StrictMono σ₀ := Z.strict.comp (hκ.comp hτ)
  obtain ⟨ν,_r₀,midChild,hν,_hr₀,hMidK,hMid,_hNarrow,hWide⟩ :=
    native_cylindrical_mixed_intermediary_rays u (P.subsequence ∘ σ₀) (shift ∘ σ₀)
      top Z.side (c ∘ σ₀) (hσ₀.tendsto_atTop.eventually hClear)
      Z.signed_excluded A.compact hm (fun n ↦ A.confined (σ₀ n))
      (fun w hw ↦ (hVal w hw).comp hτ.tendsto_atTop)
  let ξ := σ₀ ∘ ν
  have hξ : StrictMono ξ := hσ₀.comp hν
  let Px := P.refineOriginal ξ hξ
  let d := Z.clearance ∘ ξ
  let ρ (n : ℕ) := |Px.scale parent n|
  have hd (n : ℕ) : 0 < d n := Z.clearance_pos (ξ n)
  have hd₀ : Tendsto d atTop (𝓝 0) := Z.clearance_zero.comp hξ.tendsto_atTop
  have hParentAbs (n : ℕ) : 0 < |Px.scale parent n| :=
    abs_pos.2 (Z.parent_nonzero (κ (τ (ν n))))
  have hClearX : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c (ξ n)) :=
    hξ.tendsto_atTop.eventually hClear
  have hρ (n : ℕ) : 0 < ρ n := hParentAbs n
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    change Tendsto (fun n ↦ |P.scale parent (ξ n)|) atTop (𝓝 0)
    simpa only [Function.comp_apply,abs_zero] using
      (Z.parent_zero.comp hξ.tendsto_atTop).abs
  have hSmall : Tendsto (fun n ↦ Px.scale inner n/d n) atTop (𝓝 0) :=
    Z.sphere_lt_clearance.comp hξ.tendsto_atTop
  have hSep : RadialBelow d ρ := by
    have hh := (Z.clearance_lt_parent.comp hξ.tendsto_atTop).abs
    rw [abs_zero] at hh
    exact hh.congr fun n ↦ by
      change |d n/Px.scale parent n| = d n/ρ n
      rw [abs_div,abs_of_pos (hd n)]
  have hClearPhysical : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (Px.center inner n) := by
    filter_upwards [hClearX] with n hn
    change d n = cylindricalSphereClearance top (P.center inner (ξ n))
    cases top <;> simpa [c,cylindricalSphereClearance,Complex.sub_im] using hn
  let Qx := Q.refineOriginal ξ hξ
  let Rx := R.refineOriginal ξ hξ
  let Gx := A.graph.refineOriginalForPackedPlane hξ
  let hConfX := fun n ↦ A.confined (ξ n)
  let hReadX := hξ.tendsto_atTop.eventually A.physicalRead
  let hTraceX := hξ.tendsto_atTop.eventually A.trace_ball
  let hTraceEdgeX := hξ.tendsto_atTop.eventually (A.trace_closed_edge top Z.side)
  have hNear : immediateNativeAncestor P inner parent := hNearest.nearest inner parent z hParent
  have hNearX : immediateNativeAncestor Px inner parent :=
    (immediateNativeAncestor_refineOriginal_iff P hξ inner parent).2 hNear
  have hHierarchy :
      (¬ ∃ j,NativeAffineParent Px.center Px.scale Px.attachment inner j) ∨
      ∃ j,immediateNativeAncestor Px inner j ∧
        ∃ C : ℝ,∀ᶠ n in atTop,ρ n ≤ C*|Px.scale j n| :=
    Or.inr ⟨parent,hNearX,1,Eventually.of_forall fun _ ↦ by rw [one_mul]⟩
  let parentRay (t : ℝ) := P.map parent (z+(t:ℂ))
  obtain ⟨hLabel,hx,_hY,hPK,_hCK,hParentRay,_hChild,⟨rA,hrA,hOut⟩,_hIn⟩ :=
    native_packed_mixed_zero_endpoints Q R actual hz hRoot hPlane hEdge Z (hκ.comp (hτ.comp hν))
  have hqC : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0:ℝ) 1
    rw [Z.side]
    cases top <;> simp
  have hMass := original_moving_root_native_boundary_test_of_actual_maximality
    g Qx Rx hMax (actual.refineOriginal hξ) inner A.compact hConfX Gx Z.side
    (hξ.tendsto_atTop.eventually hB) hqC he.isEmbedding hei heg hegi A.smoothRead
    A.lowerLag A.upperLag A.lowerClosed A.upperClosed hClamp A.first (A.edgeLag top)
    (A.edgeClosed top) (A.edge_range top) hTraceEdgeX hReadX hTraceX A.finish
  obtain ⟨WBand,points,hSources,hF,α,hα,_hOriginal,Rmark,_hMarks⟩ :=
    cylindrical_packed_mixed_wide_readout_with_sources_of_native_tests
      Px inner (shift ∘ ξ) top Z.side hHierarchy hd hρ hd₀ hρ₀ hClearPhysical
      hSmall hSep (hc.comp hξ.tendsto_atTop)
      (D' root) A.gauge A.first A.horizontal A.vertical (A.edgeLag top) (A.edgeClosed top)
      A.compact hConfX Gx hTraceEdgeX hMass hx hm (A.frozen_edge top Z.side _ hLabel)
      (parent := parentRay) (child := midChild) hPK hMidK hParentRay hMid
      (rParent := rA) (rChild := 1) hrA hOut
      (fun t ht ↦ hWide t (zero_lt_one.trans_le ht))
  obtain ⟨ForestX,_hForestRoot,_hBubble,hParents,hRows⟩ :=
    hNearest.exists_original_refinement ξ hξ
  have hParentX : ForestX.parent inner = some (parent,z) := by
    rw [hParents]
    exact hParent
  let refineProbe := ν ∘ (WBand.select ∘ α)
  have hRefine : StrictMono refineProbe := hν.comp (WBand.strict.comp hα)
  have hLow' : RadialBelow (WBand.width 0 ∘ α)
      (fun n ↦ dist (probe (refineProbe n)) (Px.center inner (WBand.select (α n)))) := by
    rw [WBand.first]
    exact hLow.comp hRefine.tendsto_atTop
  have hHigh' : RadialBelow
      (fun n ↦ dist (probe (refineProbe n)) (Px.center inner (WBand.select (α n))))
      (WBand.width (Fin.last WBand.m) ∘ α) := by
    rw [WBand.last]
    exact hHigh.comp hRefine.tendsto_atTop
  have hLimit := cylindrical_packed_mixed_wide_nearest_probe_limit_of_endpoint_ratios
    Px inner (shift ∘ ξ) top Z.side hHierarchy hd hClearPhysical hSmall
    (hc.comp hξ.tendsto_atTop) (D' root) A.gauge A.first A.horizontal A.vertical
    (A.edgeLag top) (A.edgeClosed top) A.compact hConfX Gx hTraceEdgeX hMass
    WBand points hSources hF α hα ForestX hRows hParentX Rmark (probe ∘ refineProbe)
    (hRefine.tendsto_atTop.eventually hStrip) (hRefine.tendsto_atTop.eventually hPos)
    hLow' hHigh' (fun j hj ↦ by
      rw [hParents] at hj
      exact hRefine.tendsto_atTop.eventually (hClosest j hj))
  exact ⟨refineProbe,hRefine,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_wide_nearest_probe_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_wide_nearest_probe_subsequence

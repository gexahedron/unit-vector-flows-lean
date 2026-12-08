module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedMass
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedClearance
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometryRefine
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedEndpoints
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalMixedNarrowChain
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalMixedWideChain
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundaryActual

/-! The actual moving boundary-root sphere attaches to the filled level,
with both legs at the literal original widths and no mass assumptions. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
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

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {ι : Type} {D' : ι → ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {p : ι → R2} {lo hi K : ι → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

private theorem mixed_cast_domain_mark
    {q : R2} {low high C : Set Target} {m : ℂ → Target} {S S' : Set ℂ}
    (h : S = S') (T : FrozenPayloadOnChart D q low high C m S) :
    (h ▸ T : FrozenPayloadOnChart D q low high C m S').payload.attachmentValue = T.payload.attachmentValue := by
  subst S'
  rfl

/-- A genuinely interior sphere rooted at a selected boundary concentration
has its original infinity mark at the exact filled original point. The
transition uses the true clearance limit, separately the clear interior
and the native signed boundary telescopes, and original maximality. -/
theorem cylindrical_original_boundary_sphere_root_match
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hPlane : (actual.shapes.shape inner).edge = none)
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner))
      (K (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner)))
    (top : Bool) (hq : (p (Q.root inner)).2 = if top then 1 else 0)
    {δ : ℝ} {Z : Finset R2} {v w : R2 → Target}
    (hW : NativeSelectedBubbleWindows u P.subsequence (a (level (Q.root inner)) ∘ R.select)
      δ (K (Q.root inner)) Z v)
    {lo' hi' : ℝ → Set Target}
    (hFill : NativePunctureRemovalOutcome (D' (Q.root inner)) lo' hi' (K (Q.root inner)) Z v w)
    (hqZ : p (Q.root inner) ∈ Z)
    (hxTr : (A.gauge.symm (p (Q.root inner),w (p (Q.root inner)))).2 ∈ range (A.edgeBrane top).embedding)
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x)) :
    (Q.terminal inner).payload.attachmentValue = w (p (Q.root inner)) := by
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let shape := actual.shapes.shape inner
  have hEdgeNone : shape.edge = none := hPlane
  have hDom : P.domain inner = (univ : Set ℂ) := by
    simpa only [hEdgeNone,compactRootDomain] using shape.domain_eq
  let shape' : NativePhysicalChartShape (P.center inner) (P.scale inner) (univ : Set ℂ) :=
    ⟨shape.edge,hDom.symm.trans shape.domain_eq,shape.planeClearance,shape.literalEdge,shape.signedEdge⟩
  let T : FrozenPayloadOnChart (D' root) q (lo root) (hi root) (K root) (P.map inner) univ :=
    hDom ▸ (Q.terminal inner)
  have hMark : T.payload.attachmentValue = (Q.terminal inner).payload.attachmentValue :=
    mixed_cast_domain_mark hDom (Q.terminal inner)
  have hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner)
      (P.map inner) univ (P.attachment inner) := hDom ▸ actual.maps inner
  obtain ⟨τ,d,ρ,hτ,_,hd,hρ,hd₀,hρ₀,_,_,hI,hSep,hClear,_,_,_,hx,_,hOut,
    child,R₀,hChildK,hY,hChild,hIn⟩ :=
    native_cylindrical_original_mixed_root_endpoints hW hFill hqZ top hq
      (actual.shapes.anchors.anchor inner) shape' hEdgeNone T hMap (P.scale_nonzero inner)
  change Tendsto (fun n ↦ |P.scale inner (τ n)|/(d n/4)) atTop (𝓝 0) at hI
  change Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0) at hSep
  have hR : Tendsto (fun n ↦ |P.scale inner (τ n)|/d n) atTop (𝓝 0) := by
    have hh := hI.div_const (4:ℝ)
    rw [zero_div] at hh
    refine hh.congr fun n ↦ ?_
    have hFour : (d n/4)*4 = d n := by ring
    rw [div_div,hFour]
  have hSmall : Tendsto (fun n ↦ P.scale inner (τ n)/d n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    change Tendsto (fun n ↦ |P.scale inner (τ n)/d n|) atTop (𝓝 0)
    have hAbs (n : ℕ) : |d n| = d n := abs_of_pos (hd n)
    simpa only [abs_div,hAbs] using hR
  let Qt := Q.refineOriginal τ hτ
  let Rt := R.refineOriginal τ hτ
  let At := A.refineOriginal hτ
  have hRoot' : ¬∃ j,NativeAffineParent (fun j ↦ P.center j ∘ τ)
      (fun j ↦ P.scale j ∘ τ) P.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩
  have hClear' : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner (τ n)) := by
    filter_upwards [hClear] with n hn
    cases top <;> simpa [cylindricalSphereClearance] using hn
  obtain ⟨κ,F,m,hκ,_,hm,_,hVal⟩ := cylindrical_original_mixed_clearance_lens_of_native_fixed_mass
    (P.refineOriginal τ hτ) inner hRoot' (shift ∘ τ) (D' root) At top hq hd hd₀ hClear'
    ((actual.refineOriginal hτ).shapes.anchors.anchor inner) hSmall
    (cylindrical_original_mixed_root_clearance_mass_of_actual_maximality g Qt Rt hMax
      (actual.refineOriginal hτ) inner hRoot' At top hq hd hd₀ hSmall
      (hτ.tendsto_atTop.eventually hB) he hei heg hegi hClamp)
  let c n := P.center inner (τ n)-(shift (τ n):ℂ)
  obtain ⟨ν,r₀,midChild,hν,hr₀,hMidK,hMid,hNarrow,hWide⟩ :=
    native_cylindrical_mixed_intermediary_rays u ((P.subsequence ∘ τ) ∘ κ)
      ((shift ∘ τ) ∘ κ) top hq (c ∘ κ) (hκ.tendsto_atTop.eventually hClear)
      F A.compact hm (fun n ↦ At.confined (κ n)) hVal
  let ζ := κ ∘ ν
  let ξ := τ ∘ ζ
  have hζ : StrictMono ζ := hκ.comp hν
  have hξ : StrictMono ξ := hτ.comp hζ
  let Qx := Q.refineOriginal ξ hξ
  let Rx := R.refineOriginal ξ hξ
  let Gx := A.graph.refineOriginalForPackedPlane hξ
  let hConfX := fun n ↦ A.confined (ξ n)
  let hReadX := hξ.tendsto_atTop.eventually A.physicalRead
  let hTraceX := hξ.tendsto_atTop.eventually A.trace_ball
  let hTraceEdgeX := hξ.tendsto_atTop.eventually (A.trace_closed_edge top hq)
  have hRootX : ¬∃ j,NativeAffineParent (fun j ↦ P.center j ∘ ξ)
      (fun j ↦ P.scale j ∘ ξ) P.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hξ hj⟩
  rw [hMark] at hY hChild
  have hRays : NativePackedPlaneInteriorRays
      (selectedBubbleWindowMap u (P.subsequence ∘ ξ) (shift ∘ ξ)) (c ∘ ζ)
      (fun n ↦ |P.scale inner (ξ n)|) (fun n ↦ d (ζ n)/4) (K root) m
      (Q.terminal inner).payload.attachmentValue := by
    refine ⟨fun _ ↦ m,child,⟨hm,hY⟩,fun _ ↦ hm,fun t ↦ hChildK (mem_univ t),
      tendsto_const_nhds,hChild,⟨r₀,hr₀,?_⟩,⟨R₀,?_⟩⟩
    · exact hNarrow
    · exact fun t ht ↦ (hIn t ht).comp hζ.tendsto_atTop
  obtain ⟨_,_,_,⟨narrow⟩⟩ := cylindrical_actual_packed_sphere_narrow_interior_chain
    g Qx Rx hMax (actual.refineOriginal hξ) inner top (Eventually.of_forall fun n ↦ hd (ζ n))
    (hd₀.comp hζ.tendsto_atTop) (hζ.tendsto_atTop.eventually hClear) (hR.comp hζ.tendsto_atTop)
    (Or.inl hRootX) hRays A.compact hConfX Gx (hξ.tendsto_atTop.eventually hB)
    he.isEmbedding hei heg hegi A.smoothRead A.lowerLag A.upperLag A.lowerClosed A.upperClosed
    hClamp (fun n ↦ A.graph_first (ξ n)) hReadX hTraceX A.finish
  have hqC : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0:ℝ) 1
    rw [hq]
    cases top <;> simp
  have hMass := original_moving_root_native_boundary_test_of_actual_maximality
    g Qx Rx hMax (actual.refineOriginal hξ) inner A.compact hConfX Gx hq
    (hξ.tendsto_atTop.eventually hB) hqC he.isEmbedding hei heg hegi A.smoothRead
    A.lowerLag A.upperLag A.lowerClosed A.upperClosed hClamp A.first (A.edgeLag top)
    (A.edgeClosed top) (A.edge_range top) hTraceEdgeX hReadX hTraceX A.finish
  obtain ⟨_,_,_,⟨wide⟩⟩ := cylindrical_mixed_wide_true_root_chain_of_native_tests
    (P.refineOriginal ξ hξ) inner (shift ∘ ξ) hRootX top hq (fun n ↦ hd (ζ n)) (fun n ↦ hρ (ζ n))
    (hd₀.comp hζ.tendsto_atTop) (hρ₀.comp hζ.tendsto_atTop)
    (hζ.tendsto_atTop.eventually hClear') (hSmall.comp hζ.tendsto_atTop) (hSep.comp hζ.tendsto_atTop)
    ((actual.refineOriginal hξ).shapes.anchors.anchor inner).1
    (D' root) A.gauge A.first A.horizontal A.vertical (A.edgeLag top) (A.edgeClosed top)
    A.compact hConfX Gx hTraceEdgeX hMass hx hm hxTr
    (parent := fun _ ↦ w q) (child := midChild) (fun _ _ ↦ hx) hMidK tendsto_const_nhds hMid
    (rParent := 1) (rChild := 1) one_pos
    (fun t ht ↦ (hOut t ⟨ht.1,ht.2.le⟩).comp hζ.tendsto_atTop)
    (fun t ht ↦ hWide t (zero_lt_one.trans_le ht))
  exact narrow.mark_eq.trans wide.mark_eq

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_boundary_sphere_root_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_boundary_sphere_root_match

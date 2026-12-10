module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceUniform
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroEndpoints
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroBands
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundaryActual
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorRefine
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! The retained mixed-clearance readout has the original parent mark.
Only the existing wide-chain argument is needed to identify its chosen
constant. Auxiliary selections remain internal to that equality proof;
the original locally uniform readout and its exact finite sources are
returned on their unchanged clock. -/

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
local notation "LInv" => (Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ)

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {ι : Type} {D' : ι → ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {p : ι → R2} {lo hi K : ι → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

private theorem actual_mixed_clearance_middle_eq_parent
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (inner parent : Fin N) {top : Bool}
    (hPlane : (actual.shapes.shape inner).edge = none)
    (hEdge : (actual.shapes.shape parent).edge = some top)
    (hNear : immediateNativeAncestor P inner parent) {z : ℂ} (hz : z.im = 0)
    (hRoot : Q.root parent = Q.root inner)
    (Z : NativePackedMixedZeroSite P inner parent
      (a (level (Q.root inner)) ∘ R.select) (p (Q.root inner)) top z)
    (F : Finset ℂ) (hSigned : ∀ w, w ∈ F ↔ w ∈ HP ∧
      compactBoundaryPhysicalOffset top w+(if top then Complex.I else -Complex.I) ∈ Z.physical_excluded)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (m : Target) (hm : m ∈ K (Q.root inner))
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
        (fun _ ↦ m) atTop (HP \ (F : Set ℂ)))
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner))
      (K (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x)) :
    m = P.map parent z := by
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
            (Z.clearance (Z.select (κ n))) w))) atTop (𝓝 m) := by
    intro w hw
    exact hUniform.tendsto_at ⟨hw.1,fun hF ↦ hw.2 (hSubset hF)⟩
  let σ₀ := Z.select ∘ κ
  have hσ₀ : StrictMono σ₀ := Z.strict.comp hκ
  obtain ⟨ν,_,midChild,hν,_,hMidK,hMid,_,hWide⟩ :=
    native_cylindrical_mixed_intermediary_rays u (P.subsequence ∘ σ₀) (shift ∘ σ₀)
      top Z.side (c ∘ σ₀) (hσ₀.tendsto_atTop.eventually hClear)
      Z.signed_excluded A.compact hm (fun n ↦ A.confined (σ₀ n)) hVal
  let ξ := Z.select ∘ (κ ∘ ν)
  have hξ : StrictMono ξ := Z.strict.comp (hκ.comp hν)
  let d := Z.clearance ∘ ξ
  let ρ n := |P.scale parent (ξ n)|
  have hd (n : ℕ) : 0 < d n := Z.clearance_pos (ξ n)
  have hd₀ : Tendsto d atTop (𝓝 0) := Z.clearance_zero.comp hξ.tendsto_atTop
  have hρ (n : ℕ) : 0 < ρ n := abs_pos.2 (Z.parent_nonzero (κ (ν n)))
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ,Function.comp_apply,abs_zero] using (Z.parent_zero.comp hξ.tendsto_atTop).abs
  have hSmall : Tendsto (fun n ↦ P.scale inner (ξ n)/d n) atTop (𝓝 0) :=
    Z.sphere_lt_clearance.comp hξ.tendsto_atTop
  have hSep : RadialBelow d ρ := by
    have hh := (Z.clearance_lt_parent.comp hξ.tendsto_atTop).abs
    rw [abs_zero] at hh
    exact hh.congr fun n ↦ by
      change |d n/P.scale parent (ξ n)| = d n/ρ n
      rw [abs_div,abs_of_pos (hd n)]
  have hClearX : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c (ξ n)) :=
    hξ.tendsto_atTop.eventually hClear
  have hClearPhysical : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner (ξ n)) := by
    filter_upwards [hClearX] with n hn
    cases top <;> simpa [c,cylindricalSphereClearance,Complex.sub_im] using hn
  let Px := P.refineOriginal ξ hξ
  let Qx := Q.refineOriginal ξ hξ
  let Rx := R.refineOriginal ξ hξ
  let Gx := A.graph.refineOriginalForPackedPlane hξ
  let hConfX := fun n ↦ A.confined (ξ n)
  let hReadX := hξ.tendsto_atTop.eventually A.physicalRead
  let hTraceX := hξ.tendsto_atTop.eventually A.trace_ball
  let hTraceEdgeX := hξ.tendsto_atTop.eventually (A.trace_closed_edge top Z.side)
  have hNearX : immediateNativeAncestor Px inner parent :=
    (immediateNativeAncestor_refineOriginal_iff P hξ inner parent).2 hNear
  let parentRay (t : ℝ) := P.map parent (z+(t:ℂ))
  obtain ⟨hLabel,hx,_,hPK,_,hParent,_,⟨rA,hrA,hOut⟩,_⟩ :=
    native_packed_mixed_zero_endpoints Q R actual hz hRoot hPlane hEdge Z (hκ.comp hν)
  have hqC : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0:ℝ) 1
    rw [Z.side]
    cases top <;> simp
  have hMass := original_moving_root_native_boundary_test_of_actual_maximality
    g Qx Rx hMax (actual.refineOriginal hξ) inner A.compact hConfX Gx Z.side
    (hξ.tendsto_atTop.eventually hB) hqC he.isEmbedding hei heg hegi A.smoothRead
    A.lowerLag A.upperLag A.lowerClosed A.upperClosed hClamp A.first (A.edgeLag top)
    (A.edgeClosed top) (A.edge_range top) hTraceEdgeX hReadX hTraceX A.finish
  obtain ⟨_,_,_,⟨wide⟩⟩ := cylindrical_packed_mixed_wide_chain_of_native_tests
    Px inner (shift ∘ ξ) top Z.side (Or.inr ⟨parent,hNearX,1,Eventually.of_forall fun n ↦ by
      change ρ n ≤ 1*ρ n
      rw [one_mul]⟩) hd hρ hd₀ hρ₀ hClearPhysical hSmall hSep (hc.comp hξ.tendsto_atTop)
    (D' root) A.gauge A.first A.horizontal A.vertical (A.edgeLag top) (A.edgeClosed top)
    A.compact hConfX Gx hTraceEdgeX hMass hx hm (A.frozen_edge top Z.side _ hLabel)
    (parent := parentRay) (child := midChild) hPK hMidK hParent hMid
    (rParent := rA) (rChild := 1) hrA hOut
    (fun t ht ↦ hWide t (zero_lt_one.trans_le ht))
  exact wide.mark_eq

/-- The actual mixed site, its exact physical sources, and the same
clearance-clock readout converge to the literal original parent value.
The wide-chain identification may refine internally; the output keeps
the original κ selected by the locally uniform producer. -/
theorem cylindrical_actual_packed_mixed_clearance_parent_locally_uniform_with_sources
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (hOrder : ∀ i j,i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (inner parent : Fin N) {top : Bool}
    (hPlane : (actual.shapes.shape inner).edge = none)
    (hEdge : (actual.shapes.shape parent).edge = some top)
    (hNear : immediateNativeAncestor P inner parent) {z : ℂ} (hz : z.im = 0)
    (hRelative : Tendsto (fun n ↦ (P.center inner n-P.center parent n)/(P.scale parent n:ℂ)) atTop (𝓝 z))
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner))
      (K (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x)) :
    let root := Q.root inner
    let shift := a (level root) ∘ R.select
    let q := p root
    Q.root parent = root ∧
      ∃ (Z : NativePackedMixedZeroSite P inner parent shift q top z)
        (points : Fin N → Option ℂ) (F : Finset ℂ),
        (∀ j, IntermediateLensOldChart (P.center inner ∘ Z.select) (P.center j ∘ Z.select)
          (Z.clearance ∘ Z.select) (P.scale j ∘ Z.select) (P.attachment j) (points j)) ∧
        (∀ w, w ∈ Z.physical_excluded ↔ w = 0 ∨ ∃ j, points j = some w) ∧
        (∀ w, w ∈ F ↔ w ∈ HP ∧
          compactBoundaryPhysicalOffset top w+(if top then Complex.I else -Complex.I) ∈ Z.physical_excluded) ∧
        (∀ T, IsCompact T → T ⊆ HP \ (F : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
          Disjoint (physicalBubbleFootprint
            (cylindricalComparableCentre top shift Z.center (Z.select n))
            (cylindricalComparableScale top Z.clearance (Z.select n)) T)
            (oldNativeTrimUnion P.center P.scale P.domain P.attachment (Z.select n) m)) ∧
        ∃ (κ : ℕ → ℕ), StrictMono κ ∧ StrictMono (P.subsequence ∘ (Z.select ∘ κ)) ∧
          P.map parent z ∈ K root ∧
            (A.gauge.symm (q,P.map parent z)).2 ∈ range (A.edgeBrane top).embedding ∧
            TendstoLocallyUniformlyOn
              (fun n w ↦ selectedBubbleWindowMap u (P.subsequence ∘ (Z.select ∘ κ))
                (shift ∘ (Z.select ∘ κ)) n (boundarySourceAffine top q
                  (planeRescale (compactSignedNeckCenter top q
                    (P.center inner (Z.select (κ n))-(shift (Z.select (κ n)):ℂ)))
                    (Z.clearance (Z.select (κ n))) w)))
              (fun _ ↦ P.map parent z) atTop (HP \ (F : Set ℂ)) := by
  dsimp only
  obtain ⟨hRoot,Z,points,F,hSources,hPhysical,hSigned,hFences,κ,hκ,hOriginal,m,hm,hLabel,hUniform⟩ :=
    cylindrical_actual_packed_mixed_clearance_locally_uniform_with_sources g Q R hMax actual
      hOrder hUnique inner parent hPlane hEdge hNear hz hRelative A hB he hei heg hegi hClamp
  have hMark : m = P.map parent z :=
    actual_mixed_clearance_middle_eq_parent g Q R hMax actual inner parent
      hPlane hEdge hNear hz hRoot Z F hSigned κ hκ m hm hUniform A hB he hei heg hegi hClamp
  refine ⟨hRoot,Z,points,F,hSources,hPhysical,hSigned,hFences,κ,hκ,hOriginal,?_,?_,?_⟩
  · simpa only [hMark] using hm
  · simpa only [hMark] using hLabel
  · simpa only [hMark] using hUniform

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_clearance_parent_locally_uniform_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_clearance_parent_locally_uniform_with_sources

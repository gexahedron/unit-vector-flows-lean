module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingOccupiedUniform
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedMass
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscOrderedZeroLenses
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometryCore
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! The actual original root clearance readout retains every physical
source and uses the exact transformed signed finite set. Native fixed
mass supplies the original-map locally uniform estimate on that same
selected clock, including a clean signed boundary origin. -/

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
set_option maxHeartbeats 6500000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- The original selected clearance lens retains its exact physical old-point sources.
The same constant readout is upgraded without a second selector. -/
theorem cylindrical_original_mixed_root_clearance_locally_uniform_of_native_fixed_mass
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    (shift : ℕ → ℝ) (D' : ContinuationData Ω) {q : R2} {lo hi K : Set Target}
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence shift D' q K lo hi)
    (top : Bool) (hq : q.2 = if top then 1 else 0)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (P.center inner n))
    (hAnchor : NativeAffineRootAnchor shift (P.center inner) (P.scale inner) q)
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hMass : ∀ (τ : ℕ → ℕ) (_hτ : StrictMono τ) (F₀ F : Finset ℂ),
      (F : Set ℂ) ⊆ HP →
      (Tendsto (fun n ↦ (originalMovingRootProjectedCentre top q shift (P.center inner) (τ n) -
        P.center inner (τ n))/(d (τ n):ℂ)) atTop (𝓝 (if top then Complex.I else -Complex.I))) →
      (∀ z ∈ HP \ (F : Set ℂ), (if top then Complex.I else -Complex.I) +
        compactBoundaryPhysicalOffset top z ∉ F₀) →
      (∀ T, IsCompact T → Disjoint T (F₀ : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m)) →
      ∀ T, IsCompact T → T ⊆ HP \ (F : Set ℂ) →
        Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint (boundarySourceAffine top q) (shift (τ n))
          (planeRescale (compactSignedNeckCenter top q (P.center inner (τ n) - (shift (τ n):ℂ)))
            (d (τ n)) '' T), continuationDensity D (u (P.subsequence (τ n))).map z)
          atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (points : Fin N → Option ℂ) (F₀ F : Finset ℂ) (middle : Target),
      StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (∀ j, IntermediateLensOldChart (P.center inner ∘ τ) (P.center j ∘ τ)
        (d ∘ τ) (P.scale j ∘ τ) (P.attachment j) (points j)) ∧
      (∀ z, z ∈ F₀ ↔ z = 0 ∨ ∃ j, points j = some z) ∧
      (∀ z, z ∈ F ↔ z ∈ HP ∧
        compactBoundaryPhysicalOffset top z+(if top then Complex.I else -Complex.I) ∈ F₀) ∧
      middle ∈ K ∧ (A.gauge.symm (q,middle)).2 ∈ range (A.edgeBrane top).embedding ∧
      (∀ T, IsCompact T → Disjoint T (F₀ : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m)) ∧
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) (shift ∘ τ) n
          (boundarySourceAffine top q
            (planeRescale (compactSignedNeckCenter top q (P.center inner (τ n)-(shift (τ n):ℂ)))
              (d (τ n)) z)))
        (fun _ ↦ middle) atTop (HP \ (F : Set ℂ)) := by
  obtain ⟨τ,points,F₀,F,hτ,hOrigin,hSources,hPhysical,hSigned,hF,hDrift,hOff,hOld,_hGood⟩ :=
    P.exists_original_mixed_root_clearance_fences_with_sources inner hRoot top q hq shift
      hd hClear hInner
  let b n := compactSignedNeckCenter top q (P.center inner n-(shift n:ℂ))
  have hb : Tendsto b atTop (𝓝 0) := compactSignedNeckCenter_tendsto top hAnchor.1
  have hZero := fun T hT hTF ↦ hMass τ hτ F₀ F hF hDrift hOff hOld T hT hTF
  obtain ⟨κ,x,hκ,_,hX,hVal⟩ := cylindrical_selected_boundary_lenses_of_zero_clean_mass
    (ι := Unit) u (P.subsequence ∘ τ) hOrigin (shift ∘ τ) D' A.gauge A.first
    (A.edgeLag top) (A.edgeClosed top) top hq A.compact
    (fun n ↦ A.confined (τ n)) (A.graph.refineOriginalForPackedPlane hτ)
    (hτ.tendsto_atTop.eventually (A.trace_closed_edge top hq))
    (c := fun _ ↦ b ∘ τ) (fun _ ↦ hb.comp hτ.tendsto_atTop)
    (fun _ n ↦ compactSignedNeckCenter_real _ _ _) (d := fun _ ↦ d ∘ τ)
    (fun _ n ↦ hd (τ n)) (fun _ ↦ hd₀.comp hτ.tendsto_atTop)
    (fun _ ↦ F) (fun _ T hT hTF ↦ hZero T hT hTF)
  refine ⟨τ ∘ κ,points,F₀,F,x (),hτ.comp hκ,hOrigin.comp hκ,
    (fun j ↦ (hSources j).refine hκ),hPhysical,hSigned,(hX ()).1,(hX ()).2,
    (fun T hT hTF m ↦ hκ.tendsto_atTop.eventually (hOld T hT hTF m)),?_⟩
  exact cylindrical_selected_occupied_boundary_lens_locally_uniform
    u (P.subsequence ∘ (τ ∘ κ)) (shift ∘ (τ ∘ κ)) D' A.gauge A.first
    (A.edgeLag top) (A.edgeClosed top) top hq A.compact
    (fun n ↦ A.confined (τ (κ n))) (A.graph.refineOriginalForPackedPlane (hτ.comp hκ))
    ((hτ.comp hκ).tendsto_atTop.eventually (A.trace_closed_edge top hq))
    (hb.comp (hτ.comp hκ).tendsto_atTop) (fun n ↦ compactSignedNeckCenter_real top q _)
    (fun n ↦ hd (τ (κ n))) (hd₀.comp (hτ.comp hκ).tendsto_atTop)
    F (hX ()).1 (fun T hT hTF ↦ (hZero T hT hTF).comp hκ.tendsto_atTop)
    (fun z hz ↦ hVal () z hz)

section Actual

local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))

variable {ι : Type} {D' : ι → ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {p : ι → R2} {lo hi K : ι → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {δ₀ : ℝ} {N₀ L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}


/-- Actual original maximality supplies every fixed clean native mass;
no mass or image-smallness conclusion is an added premise. -/
theorem cylindrical_original_mixed_root_clearance_locally_uniform_of_actual_maximality
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner))
      (K (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner)))
    (top : Bool) (hq : (p (Q.root inner)).2 = if top then 1 else 0)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner n))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x)) :
    let root := Q.root inner
    let shift := a (level root) ∘ R.select
    let q := p root
    ∃ (τ : ℕ → ℕ) (points : Fin N → Option ℂ) (F₀ F : Finset ℂ) (middle : Target),
      StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (∀ j, IntermediateLensOldChart (P.center inner ∘ τ) (P.center j ∘ τ)
        (d ∘ τ) (P.scale j ∘ τ) (P.attachment j) (points j)) ∧
      (∀ z, z ∈ F₀ ↔ z = 0 ∨ ∃ j, points j = some z) ∧
      (∀ z, z ∈ F ↔ z ∈ HP ∧
        compactBoundaryPhysicalOffset top z+(if top then Complex.I else -Complex.I) ∈ F₀) ∧
      middle ∈ K root ∧ (A.gauge.symm (q,middle)).2 ∈ range (A.edgeBrane top).embedding ∧
      (∀ T, IsCompact T → Disjoint T (F₀ : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m)) ∧
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) (shift ∘ τ) n
          (boundarySourceAffine top q
            (planeRescale (compactSignedNeckCenter top q (P.center inner (τ n)-(shift (τ n):ℂ)))
              (d (τ n)) z)))
        (fun _ ↦ middle) atTop (HP \ (F : Set ℂ)) := by
  dsimp only
  exact cylindrical_original_mixed_root_clearance_locally_uniform_of_native_fixed_mass
    P inner hRoot (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) A top hq
    hd hd₀ hClear (actual.shapes.anchors.anchor inner) hInner
    (cylindrical_original_mixed_root_clearance_mass_of_actual_maximality
      g Q R hMax actual inner hRoot A top hq hd hd₀ hInner hB he hei heg hegi hClamp)

end Actual
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_mixed_root_clearance_locally_uniform_of_native_fixed_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_mixed_root_clearance_locally_uniform_of_native_fixed_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_mixed_root_clearance_locally_uniform_of_actual_maximality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_mixed_root_clearance_locally_uniform_of_actual_maximality

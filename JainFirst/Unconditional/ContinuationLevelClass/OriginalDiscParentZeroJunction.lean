module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeLimit

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceParentMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedNarrowProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideActualProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceProbeGeometry
public import Mathlib.Topology.UniformSpace.UniformApproximation
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootProjection
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryActualSmallerProbe
import all JainFirst.StripCompactnessRescaling

/-! The complete original zero-height plane-child/disc-parent junction.

One actual clearance site and parent-valued readout are selected first.
Every later nearest exterior probe lies below, at, or above clearance
on an internal strict refinement. The narrow plane, comparable mixed,
and wide signed consumers share the same literal parent value. The
strict-refinement criterion restores convergence on the supplied clock. -/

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

private theorem tendsto_of_strict_refinement
    {X : Type*} [TopologicalSpace X] (f : ℕ → X) {x : X}
    (h : ∀ τ : ℕ → ℕ, StrictMono τ →
      ∃ ν : ℕ → ℕ, StrictMono ν ∧ Tendsto (f ∘ τ ∘ ν) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  by_contra hn
  obtain ⟨U,hU,hBad⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hn
  obtain ⟨τ,hτ,hAvoid⟩ := extraction_of_frequently_atTop hBad
  obtain ⟨ν,_,hLimit⟩ := h τ hτ
  obtain ⟨n,hn⟩ := (hLimit.eventually_mem hU).exists
  exact hAvoid (ν n) hn

/-- For an actual plane child at a boundary point of an actual disc
parent, every later nearest original probe outside its full growing
circular cut converges to the filled parent value. No radial branch,
new readout or further selector is left in the conclusion. -/
theorem cylindrical_actual_disc_parent_zero_junction_from_growing_cuts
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
          (probe n-P.center parent (sel (τ n)))/(P.scale parent (sel (τ n)):ℂ))
          atTop (𝓝 z) →
        (∀ᶠ n in atTop,rad n*|P.scale inner (sel (τ n))| ≤
          ContinuationLevelClass.interiorPhysicalRadius
            (P.center inner (sel (τ n))).re (P.center inner (sel (τ n))).im (L (probe n))) →
        (∀ᶠ n in atTop,probe n ∈ complexStrip) →
        (∀ j,forest.parent j = some (parent,z) → ∀ᶠ n in atTop,
          dist (probe n) (P.center inner (sel (τ n))) ≤
            dist (probe n) (P.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (P.map parent z)) := by
  have hNear : immediateNativeAncestor P inner parent := hNearest.nearest inner parent z hParent
  have hRelative := (forest.parent_site hParent).2.2.2.1
  obtain ⟨hRoot,Z,_points,F,_hSources,_hPhysical,hSigned,_hFences,κ,hκ,hOriginal,
      hm,_hLabel,hUniform,hComparable⟩ :=
    cylindrical_actual_packed_mixed_clearance_parent_and_nearest_probes
      g Q R hMax actual hOrder hUnique inner parent hPlane hEdge hNear hz hRelative
      A hB he hei heg hegi hClamp forest hNearest hParent
  let sel := Z.select ∘ κ
  have hSel : StrictMono sel := Z.strict.comp hκ
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro τ hτ probe rad hRad hAt hOutside hStrip hClosest
  have hRatios := original_plane_probe_endpoint_ratios_from_growing_cuts
    P forest hParent (sel ∘ τ) (hSel.comp hτ) rad hRad probe hAt hOutside
  let distance (n : ℕ) := dist (probe n) (P.center inner (sel (τ n)))
  let clearance (n : ℕ) := Z.clearance (sel (τ n))
  have hPos : ∀ᶠ n in atTop,0 < distance n := hRatios.1
  apply tendsto_of_strict_refinement
  intro ψ hψ
  let family (b : Bool) : ℕ → ℝ := if b then clearance ∘ ψ else distance ∘ ψ
  have hFamily : ∀ b,∀ᶠ n in atTop,0 < family b n := by
    intro b
    cases b
    · exact hψ.tendsto_atTop.eventually hPos
    · exact Eventually.of_forall fun n ↦ Z.clearance_pos (sel (τ (ψ n)))
  obtain ⟨ν,hν,hAll⟩ := exists_common_finite_radial_subsequence family hFamily
  let ξ := ψ ∘ ν
  have hξ : StrictMono ξ := hψ.comp hν
  have hCase : RadialTrichotomy (distance ∘ ξ) (clearance ∘ ξ) := hAll false true
  rcases hCase with hBelow | hComp | hAbove
  · obtain ⟨χ,hχ,hLimit⟩ :=
      cylindrical_actual_mixed_narrow_nearest_probe_subsequence
        g Q R hMax actual inner parent hPlane hEdge hz hRoot Z F hSigned κ hκ hm hUniform
        A hB he hei heg hegi hClamp forest hNearest hParent
        (τ ∘ ξ) (hτ.comp hξ) (probe ∘ ξ)
        (hξ.tendsto_atTop.eventually hPos) (hRatios.2.1.comp hξ.tendsto_atTop) hBelow
        (fun j hj ↦ hξ.tendsto_atTop.eventually (hClosest j hj))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
  · obtain ⟨χ,hχ,v,hv,hProbe⟩ := exists_strict_occupied_complex_probe_limit
      (probe ∘ ξ) (P.center inner ∘ (sel ∘ (τ ∘ ξ))) (clearance ∘ ξ)
      (Eventually.of_forall fun n ↦ Z.clearance_pos (sel (τ (ξ n)))) hComp
    let refineProbe := ξ ∘ χ
    have hRefine : StrictMono refineProbe := hξ.comp hχ
    have hLimit := hComparable (τ ∘ refineProbe) (hτ.comp hRefine) hv
      (hRefine.tendsto_atTop.eventually hStrip) hProbe
      (fun j hj ↦ hRefine.tendsto_atTop.eventually (hClosest j hj))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
  · obtain ⟨χ,hχ,hLimit⟩ :=
      cylindrical_actual_mixed_wide_nearest_probe_subsequence
        g Q R hMax actual inner parent hPlane hEdge hz hRoot Z F hSigned κ hκ hm hUniform
        A hB he hei heg hegi hClamp forest hNearest hParent
        (τ ∘ ξ) (hτ.comp hξ) (probe ∘ ξ)
        (hξ.tendsto_atTop.eventually hStrip) (hξ.tendsto_atTop.eventually hPos)
        hAbove (hRatios.2.2.comp hξ.tendsto_atTop)
        (fun j hj ↦ hξ.tendsto_atTop.eventually (hClosest j hj))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_parent_zero_junction_from_growing_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_parent_zero_junction_from_growing_cuts

module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedClearance
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedOuterCleanMass

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedClearanceFences
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometryCore
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! Exact maximality pays the native signed fixed tests of the mixed
packed sphere, including the finite nonzero drift at true clearance. -/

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

/-- The actual compressed clearance lens of a height-zero packed
sphere under its nearest signed disc has one physical limit value.
Every clean test is excluded by the actual-map maximum, at the exact
finite drift ±i. The occupied finite sites and clock are those of
the original packed geometry. -/
theorem cylindrical_actual_packed_mixed_clearance_constant
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    {inner parent : Fin N} {top : Bool} {z : ℂ}
    (Z : NativePackedMixedZeroSite P inner parent
      (a (level (Q.root inner)) ∘ R.select) (p (Q.root inner)) top z)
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
    ∃ (κ : ℕ → ℕ), StrictMono κ ∧ StrictMono (P.subsequence ∘ (Z.select ∘ κ)) ∧
      ∃ middle ∈ K root,
        (A.gauge.symm (q,middle)).2 ∈ range (A.edgeBrane top).embedding ∧
        ∀ w ∈ HP \ (Z.signed_excluded : Set ℂ),
          Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ (Z.select ∘ κ))
            (shift ∘ (Z.select ∘ κ)) n (boundarySourceAffine top q
              (planeRescale (compactSignedNeckCenter top q
                (P.center inner (Z.select (κ n))-(shift (Z.select (κ n)):ℂ)))
                (Z.clearance (Z.select (κ n))) w))) atTop (𝓝 middle) := by
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let τ := Z.select
  let d := Z.clearance
  let b n := compactSignedNeckCenter top q (P.center inner n-(shift n:ℂ))
  have hτ := Z.strict
  have hτT := hτ.tendsto_atTop
  have hOrig := Z.original_strict
  let Qτ := Q.refineOriginal τ hτ
  let Rτ := R.refineOriginal τ hτ
  have hAd := fun j x hx hp hs ↦ intermediate_lens_ancestor_rates_refine_eventual
    inner P.scale_nonzero (P.pair inner) Z.ancestor_rates hτ j x hx hp hs
  have hc (n : ℕ) : P.center inner n-(shift n:ℂ) = Z.center n := by
    rw [Z.center_eq]
    abel
  have hb : Tendsto b atTop (𝓝 0) := (compactSignedNeckCenter_tendsto top Z.anchored).congr fun n ↦ by
    exact congrArg (compactSignedNeckCenter top q) (hc n).symm
  have hqC : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0:ℝ) 1
    rw [Z.side]
    cases top <;> simp
  have hDrift : Tendsto (fun n ↦
      (cylindricalComparableCentre top (shift ∘ τ) (fun n ↦ P.center inner (τ n)-(shift (τ n):ℂ)) n -
        ((shift (τ n):ℂ)+(P.center inner (τ n)-(shift (τ n):ℂ))))/(d (τ n):ℂ))
      atTop (𝓝 (if top then Complex.I else -Complex.I)) := by
    refine (Z.projected_drift.comp hτT).congr fun n ↦ ?_
    change (cylindricalComparableCentre top shift Z.center (τ n)-P.center inner (τ n))/
        (d (τ n):ℂ) =
      (cylindricalComparableCentre top (shift ∘ τ) (fun n ↦ P.center inner (τ n)-(shift (τ n):ℂ)) n -
        ((shift (τ n):ℂ)+(P.center inner (τ n)-(shift (τ n):ℂ))))/(d (τ n):ℂ)
    have hC : (fun k ↦ P.center inner (τ k)-(shift (τ k):ℂ)) = Z.center ∘ τ :=
      funext fun k ↦ hc (τ k)
    have hP : ((shift (τ n):ℂ)+(P.center inner (τ n)-(shift (τ n):ℂ))) =
        P.center inner (τ n) := by abel
    rw [hP,hC]
    rfl
  have hOff (w : ℂ) (hw : w ∈ HP \ (Z.signed_excluded : Set ℂ)) :
      (if top then Complex.I else -Complex.I)+((if top then -(1:ℝ) else 1):ℂ)*w ∉ Z.physical_excluded := by
    have hh := Z.signed_off w hw
    cases top <;> simpa [compactBoundaryPhysicalOffset,add_comm] using hh
  have hZero : ∀ T, IsCompact T → T ⊆ HP \ (Z.signed_excluded : Set ℂ) →
      Tendsto (fun n ↦ ∫ w in originalNeckProbeFootprint (boundarySourceAffine top q) (shift (τ n))
        (planeRescale (b (τ n)) (d (τ n)) '' T),
        continuationDensity D (u (P.subsequence (τ n))).map w) atTop (𝓝 0) := by
    intro T hT hTF
    have hMass := (cylindrical_actual_mixed_outer_clean_fixed_mass_zero
      g Qτ Rτ hMax (actual.refineOriginal hτ) inner (fun n ↦ Z.clearance_pos (τ n))
      (Z.clearance_zero.comp hτT) (Z.sphere_lt_clearance.comp hτT) hAd
      A.compact (fun n ↦ A.confined (τ n)) (A.graph.refineOriginalForPackedPlane hτ)
      Z.physical_excluded Z.signed_excluded Z.signed_excluded_subset Z.physical_fences
      Z.side hDrift hOff (hτT.eventually hB) hqC he.isEmbedding hei heg hegi A.smoothRead
      A.lowerLag A.upperLag A.lowerClosed A.upperClosed hClamp A.first (A.edgeLag top)
      (A.edgeClosed top) (A.edge_range top) (hτT.eventually (A.trace_closed_edge top Z.side))
      (hτT.eventually A.physicalRead) (hτT.eventually A.trace_ball) A.finish hT hTF).2
    refine hMass.congr fun n ↦ ?_
    rw [show b (τ n) = compactSignedNeckCenter top q (P.center inner (τ n)-(shift (τ n):ℂ)) from rfl,
      original_moving_root_signed_lens_footprint_eq top q shift (P.center inner),
      original_moving_root_projected_centre_eq_comparable top q Z.side shift (P.center inner) (τ n)]
    rfl
  obtain ⟨κ,x,hκ,_,hX,hVal⟩ := cylindrical_selected_boundary_lenses_of_zero_clean_mass
    (ι := Unit) u (P.subsequence ∘ τ) hOrig (shift ∘ τ) (D' root) A.gauge A.first
    (A.edgeLag top) (A.edgeClosed top) top Z.side A.compact
    (fun n ↦ A.confined (τ n)) (A.graph.refineOriginalForPackedPlane hτ)
    (hτT.eventually (A.trace_closed_edge top Z.side))
    (c := fun _ ↦ b ∘ τ) (fun _ ↦ hb.comp hτT) (fun _ n ↦ compactSignedNeckCenter_real _ _ _)
    (d := fun _ ↦ d ∘ τ) (fun _ n ↦ Z.clearance_pos (τ n)) (fun _ ↦ Z.clearance_zero.comp hτT)
    (fun _ ↦ Z.signed_excluded) (fun _ T hT hTF ↦ hZero T hT hTF)
  refine ⟨κ,hκ,hOrig.comp hκ,x (), (hX ()).1,(hX ()).2,?_⟩
  intro w hw
  exact hVal () w hw

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_clearance_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_packed_mixed_clearance_constant

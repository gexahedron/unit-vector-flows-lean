module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedClearanceFences
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometryCore
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedOuterCleanMass

/-! Exact maximality pays the native signed fixed tests of the mixed
original root, including the finite nonzero drift at true clearance. -/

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

/-- Every true old-clean native signed compact test at the actual
clearance scale has zero limiting mass, including its nonzero
normal drift. Both finite exception sets refer to old original
packed cores. -/
theorem cylindrical_original_mixed_root_clearance_mass_of_actual_maximality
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
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x)) :
    let root := Q.root inner
    let shift := a (level root) ∘ R.select
    let q := p root
    ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (F₀ F : Finset ℂ),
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
          atTop (𝓝 0) := by
  dsimp only
  intro τ hτ F₀ F hF hDrift hOff hOld T hT hTF
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let Qt := Q.refineOriginal τ hτ
  let Rt := R.refineOriginal τ hτ
  have hAd := P.original_moving_root_ancestor_rates_after_refine inner hRoot hτ (d ∘ τ)
  have hc : ∀ n, (shift (τ n):ℂ)+(P.center inner (τ n)-(shift (τ n):ℂ)) = P.center inner (τ n) :=
    fun n ↦ by abel
  have hProj (n : ℕ) := original_moving_root_projected_centre_eq_comparable top q hq shift
    (P.center inner) (τ n)
  have hDrift' : Tendsto (fun n ↦
      (cylindricalComparableCentre top (shift ∘ τ) (fun n ↦ P.center inner (τ n)-(shift (τ n):ℂ)) n -
        ((shift (τ n):ℂ)+(P.center inner (τ n)-(shift (τ n):ℂ))))/(d (τ n):ℂ))
      atTop (𝓝 (if top then Complex.I else -Complex.I)) := by
    refine hDrift.congr fun n ↦ ?_
    rw [hc n,hProj n] ; rfl
  have hOff' (z : ℂ) (hz : z ∈ HP \ (F : Set ℂ)) :
      (if top then Complex.I else -Complex.I) + ((if top then -(1:ℝ) else 1):ℂ)*z ∉ F₀ := by
    have hh := hOff z hz
    cases top <;> simpa [compactBoundaryPhysicalOffset] using hh
  have hqC : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0:ℝ) 1
    rw [hq]
    cases top <;> simp
  have hM := (cylindrical_actual_mixed_outer_clean_fixed_mass_zero g Qt Rt hMax
    (actual.refineOriginal hτ) inner (fun n ↦ hd (τ n)) (hd₀.comp hτ.tendsto_atTop)
    (hInner.comp hτ.tendsto_atTop) hAd A.compact (fun n ↦ A.confined (τ n)) (A.graph.refineOriginalForPackedPlane hτ) F₀ F hF hOld hq
    hDrift' hOff' (hτ.tendsto_atTop.eventually hB) hqC he.isEmbedding hei heg hegi A.smoothRead
    A.lowerLag A.upperLag A.lowerClosed A.upperClosed hClamp A.first (A.edgeLag top)
    (A.edgeClosed top) (A.edge_range top) (hτ.tendsto_atTop.eventually (A.trace_closed_edge top hq))
    (hτ.tendsto_atTop.eventually A.physicalRead) (hτ.tendsto_atTop.eventually A.trace_ball) A.finish hT hTF).2
  refine hM.congr fun n ↦ ?_
  rw [original_moving_root_signed_lens_footprint_eq top q shift (P.center inner),hProj n] ; rfl

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_mixed_root_clearance_mass_of_actual_maximality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_mixed_root_clearance_mass_of_actual_maximality

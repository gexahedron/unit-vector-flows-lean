module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedClearanceFences
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscOrderedZeroLenses
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometryCore
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! The true original mixed clearance lens with finite confirmed old
holes has one literal signed limit. The only analytic input is the
fixed-native-test maximality statement at its exact nonzero pivot. -/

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

theorem cylindrical_original_mixed_clearance_lens_of_native_fixed_mass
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
    ∃ (τ : ℕ → ℕ) (F : Finset ℂ) (middle : Target),
      StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧ middle ∈ K ∧
      (A.gauge.symm (q,middle)).2 ∈ range (A.edgeBrane top).embedding ∧
      ∀ z ∈ HP \ (F : Set ℂ),
        Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) (shift ∘ τ) n
          (boundarySourceAffine top q
            (planeRescale (compactSignedNeckCenter top q (P.center inner (τ n) - (shift (τ n):ℂ)))
              (d (τ n)) z))) atTop (𝓝 middle) := by
  obtain ⟨τ,F₀,F,hτ,hOrigin,_,hF,_,hDrift,hOff,hOld,_⟩ :=
    P.exists_original_mixed_root_clearance_fences inner hRoot top q hq shift hd hClear hInner
  let b n := compactSignedNeckCenter top q (P.center inner n-(shift n:ℂ))
  have hb : Tendsto b atTop (𝓝 0) := compactSignedNeckCenter_tendsto top hAnchor.1
  obtain ⟨κ,x,hκ,_,hX,hVal⟩ := cylindrical_selected_boundary_lenses_of_zero_clean_mass
    (ι := Unit) u (P.subsequence ∘ τ) hOrigin (shift ∘ τ) D' A.gauge A.first
    (A.edgeLag top) (A.edgeClosed top) top hq A.compact
    (fun n ↦ A.confined (τ n)) (A.graph.refineOriginalForPackedPlane hτ)
    (hτ.tendsto_atTop.eventually (A.trace_closed_edge top hq)) (c := fun _ ↦ b ∘ τ) (fun _ ↦ hb.comp hτ.tendsto_atTop)
    (fun _ n ↦ compactSignedNeckCenter_real _ _ _) (d := fun _ ↦ d ∘ τ)
    (fun _ n ↦ hd (τ n)) (fun _ ↦ hd₀.comp hτ.tendsto_atTop) (fun _ ↦ F)
    (fun _ T hT hTF ↦ hMass τ hτ F₀ F hF hDrift hOff hOld T hT hTF)
  refine ⟨τ ∘ κ,F,x (),hτ.comp hκ,hOrigin.comp hκ,(hX ()).1,(hX ()).2,?_⟩
  intro z hz
  simpa only [Function.comp_apply,selectedBubbleWindowMap_eq,b] using hVal () z hz

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_mixed_clearance_lens_of_native_fixed_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_mixed_clearance_lens_of_native_fixed_mass

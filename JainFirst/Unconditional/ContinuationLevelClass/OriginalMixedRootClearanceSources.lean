module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedClearanceFences
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceSources
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceSources

/-! True physical old-chart sources at an original boundary-root sphere's
clearance width. The signed exclusions are exactly the transformed
physical set. In particular, the projected boundary origin is not added
unless an actual physical source puts it there. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

/-- Retain the actual physical source points and exact signed finite set
on the same original root clock. The root hypothesis discharges every
ancestor-rate premise of the old-chart fence producer. -/
theorem PhysicalAffinePacking.exists_original_mixed_root_clearance_fences_with_sources
    (P : PhysicalAffinePacking u δ N) (inner : Fin N)
    (hRoot : ¬∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    (top : Bool) (q : R2) (hq : q.2 = if top then 1 else 0) (shift : ℕ → ℝ)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (P.center inner n))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0)) :
    let b n := compactSignedNeckCenter top q (P.center inner n-(shift n:ℂ))
    let ℓ := if top then Complex.I else -Complex.I
    ∃ (τ : ℕ → ℕ) (points : Fin N → Option ℂ) (F₀ F : Finset ℂ),
      StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      (∀ j, IntermediateLensOldChart (P.center inner ∘ τ) (P.center j ∘ τ)
        (d ∘ τ) (P.scale j ∘ τ) (P.attachment j) (points j)) ∧
      (∀ z, z ∈ F₀ ↔ z = 0 ∨ ∃ j, points j = some z) ∧
      (∀ z, z ∈ F ↔ z ∈ HP ∧ compactBoundaryPhysicalOffset top z+ℓ ∈ F₀) ∧
      (F : Set ℂ) ⊆ HP ∧
      Tendsto (fun n ↦
        (originalMovingRootProjectedCentre top q shift (P.center inner) (τ n)-
          P.center inner (τ n))/(d (τ n):ℂ)) atTop (𝓝 ℓ) ∧
      (∀ z ∈ HP \ (F : Set ℂ), ℓ+compactBoundaryPhysicalOffset top z ∉ F₀) ∧
      (∀ T, IsCompact T → Disjoint T (F₀ : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (τ n)) (d (τ n)) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m)) ∧
      ∀ T, IsCompact T → T ⊆ HP \ (F : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (originalNeckProbeFootprint (boundarySourceAffine top q) (shift (τ n))
          (planeRescale (b (τ n)) (d (τ n)) '' T))
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (τ n) m) := by
  let ℓ := if top then Complex.I else -Complex.I
  have hRatio : Tendsto (fun n ↦ d n/d n) atTop (𝓝 (1:ℝ)) :=
    tendsto_const_nhds.congr fun n ↦ (div_self (hd n).ne').symm
  have hDrift : Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q shift (P.center inner) n-
        P.center inner n)/(d n:ℂ)) atTop (𝓝 ℓ) := by
    simpa only [ℓ,Complex.ofReal_one,mul_one] using
      original_moving_root_projected_centre_drift top q hq shift (P.center inner)
        hd hClear hRatio
  obtain ⟨τ,points,F₀,_F,G,hτ,hOriginal,hSources,hPhysical,_hF,_hF0,_hOff,
    hOld,_hSigned,hTrue,hGood⟩ :=
    exists_packed_mixed_projected_signed_fences_with_sources P inner top (fun _ : Unit ↦ d)
      (fun _ ↦ hd) (fun _ ↦ hInner)
      (fun _ j z hz hAt hSmall ↦ (hRoot ⟨j,z,hz,hAt,hSmall⟩).elim)
      (originalMovingRootProjectedCentre top q shift (P.center inner))
      (fun _ ↦ ℓ) (fun _ ↦ hDrift)
  refine ⟨τ,points (),F₀ (),G (),hτ,hOriginal,hSources (),hPhysical (),hTrue (),
    (fun z hz ↦ ((hTrue () z).1 hz).1),hDrift.comp hτ.tendsto_atTop,?_,hOld (),?_⟩
  · intro z hz hRaw
    apply hz.2
    exact (hTrue () z).2 ⟨hz.1,by simpa only [add_comm] using hRaw⟩
  · intro T hT hTF m
    filter_upwards [hGood () T hT hTF m] with n hn
    rw [original_moving_root_signed_lens_footprint_eq top q shift (P.center inner)]
    exact hn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_mixed_root_clearance_fences_with_sources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_original_mixed_root_clearance_fences_with_sources

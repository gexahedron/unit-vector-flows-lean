module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardPhysicalMap
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Discharge the buffered joint compactified map readout using the
actual selected displaced chart and same two literal component tubes.
No continuity of an arbitrary family of physical charts is assumed. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Mid" => (Set.prod (Ioo (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Buffer" => (Set.prod (Icc (-2 : ℝ) 2) (Icc (0 : ℝ) 1))

variable {X Y E H M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ PL) (T : SpatialStripTube I (M := M) δ PR)
  (a : C(Square,X)) (b : C(Square,Y))
  {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
  {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
  (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)

set_option quotPrecheck false in
local notation "left" => (fun z : Point ↦ a (stripParameter z.1,chordParameter z.2))
set_option quotPrecheck false in
local notation "right" => (fun z : Point ↦ b (stripParameter z.1,chordParameter z.2))

/-- Uniformly on the true long ray, the original compactified
tube is jointly continuous for every continuous length parameter,
including both exact outer compactified ends. -/
theorem exists_retained_neck_compactifiedTube_continuity
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hLc : ContDiffOn ℝ ∞ left closedStrip) (hRc : ContDiffOn ℝ ∞ right closedStrip)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hRead₀ : ∀ s x, x ∈ ball (0 : E) r₀ → F₀ ((left) s,x) = S.coordinateTube ψ (s,x))
    (hRead₁ : ∀ s x, x ∈ ball (0 : E) r₁ → F₁ ((right) s,x) = T.coordinateTube ψ (s,x))
    (hSource₀ : ∀ s x, x ∈ ball (0 : E) r₀ → ((left) s,x) ∈ U₀ → S.tube (s,x) ∈ ψ.source)
    (hSource₁ : ∀ s x, x ∈ ball (0 : E) r₁ → ((right) s,x) ∈ U₁ → T.tube (s,x) ∈ ψ.source)
    (hChart : ball (0 : E) rChart ⊆ ψ.target) {ρ : ℝ} (hρN : ρ ≤ N.radius)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 (S.radius)))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 (T.radius))) :
    ∃ L : ℝ, ∀ {α : Type} [TopologicalSpace α] (len : α → ℝ),
      Continuous len → (∀ p, L ≤ len p) →
      ContinuousOn (fun p : α × (Square × E) ↦ DirectSplice.compactifiedTube ψ S T eL eR (len p.1) p.2)
        (univ ×ˢ ((univ : Set Square) ×ˢ ball (0 : E) ρ)) := by
  obtain ⟨trim₀,_,hG⟩  := CoefficientAssembly.exists_retained_neckTube_geometry ψ S T a b N
    hU₀ hU₁ hF₀ hF₁ hLc hRc hr₀ hr₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart
  obtain ⟨trim₁,_,hFeatures⟩ := N.tail_features
  let L := max trim₀ trim₁ + 2
  refine ⟨L,fun {α} _ len hlen hL ↦ ?_⟩
  let Λ := compactChordSplice F₀ F₁ eL eR
  let O := N.features ×ˢ ball (0 : E) N.radius
  have hΛ : ContinuousOn Λ O := N.smooth.continuousOn
  have hBuf : Mid ⊆ Buffer := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hSub : ball (0 : E) ρ ⊆ ball 0 N.radius := ball_subset_ball hρN
  have hG₀ (p : α) : trim₀+2 ≤ len p :=
    (add_le_add (le_max_left _ _) le_rfl).trans (hL p)
  have hG₁ (p : α) : trim₁+2 ≤ len p :=
    (add_le_add (le_max_right _ _) le_rfl).trans (hL p)
  refine DirectSplice.continuousOn_cylindrical_compactifiedTube_parameter ψ S T eL eR len hlen
    hRad₀ hRad₁ (DirectSplice.continuousOn_cylindrical_middleTube_of_retainedFeature ψ S T eL eR
      len hlen (left) (right) hLc hRc Λ O hΛ ?_ ?_ ?_ ?_ ?_)
  · intro p z hz x hx
    refine ⟨?_, hSub hx⟩
    have hz' : |z.1| ≤ len p - trim₁ :=
      (abs_le.mpr (hBuf hz).1).trans (by linarith [hG₁ p])
    simpa [spatialSpliceMiddleFeature] using hFeatures (len p) z.1 (chordParameter z.2) hz'
  · intro p z hz x hx
    exact (hG (len p) 2 (hG₀ p)).2.2.2.2.1 z (hBuf hz) x (hSub hx)
  · intro p z hz x hx
    exact ((hG (len p) 2 (hG₀ p)).2.2.2.2.2.1 z (hBuf hz) x (hSub hx)).1
  · intro p z hz x hx hSide
    exact (hG (len p) 2 (hG₀ p)).2.2.2.2.2.2.2.1 z (hBuf hz) x (hSub hx) hSide
  · intro p z hz x hx hSide
    exact (hG (len p) 2 (hG₀ p)).2.2.2.2.2.2.2.2 z (hBuf hz) x (hSub hx) hSide

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_retained_neck_compactifiedTube_continuity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_retained_neck_compactifiedTube_continuity

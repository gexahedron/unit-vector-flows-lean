module

public import JainFirst.Native.BlockF2FrameAtlasFredholm
public import JainFirst.Native.BlockF2TwoTailCover

/-!
# Native Fredholmness from two genuine end frames and local core frames

A compactness argument selects the finite core cover. The two end frames
supply the remaining patches and the Fredholm construction then uses the
actual constant corner models in the literal weighted norm.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "V" => CornerCoordinates
local notation "Point" => (ℝ × ℝ)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual global weighted operator is Fredholm once smooth local frames
exist on the compact core and the two stated corner frames cover the tails.
The proof constructs the finite cover and both sides of the parametrix. -/
theorem exists_smallWeight_isFredholm_blockStripJetOperator_of_core_and_ends
    {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (P : PlaneField) (J S : Point → Endomorphism) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hJ : ContinuousOn J Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖J z‖ ≤ L)
    (κ : ℝ) (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : BlockStripLocalCornerFrame (t := t) P J κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hcore : ∀ z ∈ stripCutoffCore R, ∃ F : BlockStripLocalCornerFrame (t := t) P J κ,
      z ∈ F.region) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε → (blockStripJetOperator δ P 4 M).IsFredholm := by
  let U := fun F : BlockStripLocalCornerFrame (t := t) P J κ ↦ F.region
  have hcover : stripCutoffCore R ⊆ ⋃ i, U i := fun z hz ↦ mem_iUnion.mpr (hcore z hz)
  obtain ⟨F, index, φ, hφ, hφL, hφR, hφcore, hφcover, R', htailL, htailR⟩ :=
    exists_compactCore_and_twoTail_strip_cutoffs R hR U (fun F ↦ F.regionOpen) hcover
  let G : (Bool ⊕ F) → BlockStripLocalCornerFrame (t := t) P J κ :=
    Sum.elim (fun b ↦ if b then right else left) (fun j ↦ index j.val)
  have hsupp (i : Bool ⊕ F) : tsupport (φ i) ⊆ (G i).region := by
    cases i with
    | inl b =>
      cases b with
      | false => exact hφL.trans hleft
      | true => exact hφR.trans hright
    | inr j => exact hφcore j
  exact exists_smallWeight_isFredholm_blockStripJetOperator_of_localFrames ht0 ht P J S M hM
    hJ hS hJb κ hκ hSd G φ hφ hsupp hφcover (Sum.inl false) (Sum.inl true) R' htailL htailR

end JainFirst.Native.Slice.Block

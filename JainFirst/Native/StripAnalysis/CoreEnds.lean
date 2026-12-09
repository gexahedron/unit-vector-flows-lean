module

public import JainFirst.Native.StripAnalysis.FrameAtlas
public import JainFirst.Native.BlockF2TwoTailCover

/-!
# Native Fredholmness from two genuine end frames and local core frames

A compactness argument selects the finite core cover. The two end frames
supply the remaining patches and the Fredholm construction then uses the
actual compatible transverse models in the literal weighted norm.
-/

public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripCutoffCore exists_compactCore_and_twoTail_strip_cutoffs stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem exists_stripFrameCover_of_core_and_ends
    {P : PlaneField} {J : Point → Endomorphism} {κ : ℝ}
    {ι : Type} (frame : ι → StripTransverseLocalFrame P J κ)
    (R : ℝ) (hR : 0 ≤ R) (left right : ι)
    (hleft : {z : Point | z.1 < -R} ⊆ (frame left).region)
    (hright : {z : Point | R < z.1} ⊆ (frame right).region)
    (hcore : ∀ z ∈ stripCutoffCore R, ∃ i, z ∈ (frame i).region) :
    ∃ (ι' : Type) (_ : Fintype ι') (index : ι' → ι) (φ : ι' → Point → ℝ)
      (leftIndex rightIndex : ι') (R' : ℝ),
      (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      (∀ i, tsupport (φ i) ⊆ (frame (index i)).region) ∧
      (∀ z ∈ Floer.closedStrip, ∃ i, φ i z ≠ 0) ∧
      (∀ z ∈ Floer.openStrip, z.1 < -R' → ∀ i ≠ leftIndex, z ∉ tsupport (φ i)) ∧
      (∀ z ∈ Floer.openStrip, R' < z.1 → ∀ i ≠ rightIndex, z ∉ tsupport (φ i)) := by
  classical
  let U := fun i ↦ (frame i).region
  have hcover : stripCutoffCore R ⊆ ⋃ i, U i := fun z hz ↦ mem_iUnion.mpr (hcore z hz)
  obtain ⟨F, index, φ, hφ, hφL, hφR, hφcore, hφcover, R', htailL, htailR⟩ :=
    exists_compactCore_and_twoTail_strip_cutoffs R hR U (fun i ↦ (frame i).regionOpen) hcover
  let G : (Bool ⊕ F) → ι := Sum.elim (fun b ↦ if b then right else left) (fun j ↦ index j.val)
  have hsupp (i : Bool ⊕ F) : tsupport (φ i) ⊆ (frame (G i)).region := by
    cases i with
    | inl b =>
      cases b with
      | false => exact hφL.trans hleft
      | true => exact hφR.trans hright
    | inr j => exact hφcore j
  exact ⟨Bool ⊕ F, inferInstance, G, φ, Sum.inl false, Sum.inl true, R', hφ, hsupp, hφcover, htailL, htailR⟩

/-- The actual global weighted operator is Fredholm once smooth local frames
exist on the compact core and the two stated model frames cover the tails.
The proof constructs the finite cover and both sides of the parametrix. -/
theorem exists_smallWeight_isFredholm_stripJetOperator_of_core_and_ends
    (P : PlaneField) (J S : Point → Endomorphism) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hJ : ContinuousOn J Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖J z‖ ≤ L)
    (κ : ℝ) (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : StripTransverseLocalFrame P J κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hcore : ∀ z ∈ stripCutoffCore R, ∃ F : StripTransverseLocalFrame P J κ,
      z ∈ F.region) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε → (stripJetOperator δ P 4 M).IsFredholm := by
  obtain ⟨ι, hi, G, φ, li, ri, T, hφ, hsupp, hcover, htailL, htailR⟩ :=
    exists_stripFrameCover_of_core_and_ends (fun F : StripTransverseLocalFrame P J κ ↦ F)
      R hR left right hleft hright hcore
  let _ : Fintype ι := hi
  exact exists_smallWeight_isFredholm_stripJetOperator_of_localFrames P J S M hM
    hJ hS hJb κ hκ hSd G φ hφ hsupp hcover li ri T htailL htailR

/-- A given weight is retained whenever all selected core and end references
have an actual constant inverse at that same weight. -/
theorem isFredholm_stripJetOperator_of_core_and_ends_at_weight
    (δ : ℝ) (hδ : 0 ≤ δ) (P : PlaneField) (J S : Point → Endomorphism) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hJ : ContinuousOn J Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖J z‖ ≤ L)
    (κ : ℝ) (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (R : ℝ) (hR : 0 ≤ R)
    (left right : StripTransverseLocalFrame P J κ)
    (hleft : {z : Point | z.1 < -R} ⊆ left.region)
    (hright : {z : Point | R < z.1} ⊆ right.region)
    (hLeftInv : (stripConstantPrincipal (left.model.principal 0) δ left.model.planes 4).IsInvertible)
    (hRightInv : (stripConstantPrincipal (right.model.principal 0) δ right.model.planes 4).IsInvertible)
    (hcore : ∀ z ∈ stripCutoffCore R, ∃ F : StripTransverseLocalFrame P J κ,
      z ∈ F.region ∧ (stripConstantPrincipal (F.model.principal 0) δ F.model.planes 4).IsInvertible) :
    (stripJetOperator δ P 4 M).IsFredholm := by
  let Frame := {F : StripTransverseLocalFrame P J κ //
    (stripConstantPrincipal (F.model.principal 0) δ F.model.planes 4).IsInvertible}
  have hcore' (z : Point) (hz : z ∈ stripCutoffCore R) : ∃ F : Frame, z ∈ F.val.region := by
    obtain ⟨F, hF, hInv⟩ := hcore z hz
    exact ⟨⟨F, hInv⟩, hF⟩
  obtain ⟨ι, hi, G, φ, li, ri, T, hφ, hsupp, hcover, htailL, htailR⟩ :=
    exists_stripFrameCover_of_core_and_ends (fun F : Frame ↦ F.val)
      R hR ⟨left, hLeftInv⟩ ⟨right, hRightInv⟩ hleft hright hcore'
  let _ : Fintype ι := hi
  exact isFredholm_stripJetOperator_of_localFrames_at_weight δ hδ P J S M hM
    hJ hS hJb κ hκ hSd (fun i ↦ (G i).val) φ hφ hsupp hcover li ri T htailL htailR
      (fun i ↦ (G i).property)

end JainFirst.Native.StripAnalysis

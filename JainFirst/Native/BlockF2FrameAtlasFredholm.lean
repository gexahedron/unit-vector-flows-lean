module

public import JainFirst.Native.BlockF2EndCornerPatch
public import JainFirst.Native.BlockF2NormalizedCutoffBounds
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Fredholm assembly from smooth local frame fields

Starting with a finite subordinate scalar cover and explicit local frame
bounds, normalize the cutoffs, construct the genuine bounded patch maps, and
apply the actual common-weight corner parametrix on the raw strip domain.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => CornerCoordinates
local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Local frame data before multiplying by any cutoff. The rate controls
its first jets on the actual open strip. -/
structure BlockStripLocalCornerFrame {t : ℝ} (P : PlaneField)
    (J : Point → Endomorphism) (κ : ℝ) where
  /-- The actual model corner used on this patch. -/
  corner : Corner t
  /-- The open region of the uncut local frame. -/
  region : Set Point
  /-- Openness of the frame region. -/
  regionOpen : IsOpen region
  /-- The map into the model fibre. -/
  intoModel : Point → Endomorphism
  /-- The inverse map to the original fibre. -/
  outOfModel : Point → Endomorphism
  /-- Smoothness of the frame, within the closed strip. -/
  intoSmooth : ContDiffOn ℝ ∞ intoModel (region ∩ Floer.closedStrip)
  /-- Smoothness of its inverse, within the closed strip. -/
  outSmooth : ContDiffOn ℝ ∞ outOfModel (region ∩ Floer.closedStrip)
  /-- The two maps are inverse on the closed strip inside the region. -/
  inverse : ∀ z ∈ region ∩ Floer.closedStrip,
    LeftInverse (outOfModel z) (intoModel z) ∧ RightInverse (outOfModel z) (intoModel z)
  /-- The principal structures intertwine pointwise inside the patch. -/
  principal : ∀ z ∈ region ∩ Floer.closedStrip, ∀ v,
    cornerPrincipalField corner z (intoModel z v) = intoModel z (J z v)
  /-- The map into the model preserves the two actual boundary conditions. -/
  intoPlanes : ∀ s, ((s, 0) ∈ region →
    MapsTo (intoModel (s, 0)) (P false s) (lowerCornerPlane corner)) ∧
    ((s, 1) ∈ region → MapsTo (intoModel (s, 1)) (P true s) (upperCornerPlane corner))
  /-- The inverse maps both model planes back to the prescribed planes. -/
  outPlanes : ∀ s, ((s, 0) ∈ region →
    MapsTo (outOfModel (s, 0)) (lowerCornerPlane corner) (P false s)) ∧
    ((s, 1) ∈ region → MapsTo (outOfModel (s, 1)) (upperCornerPlane corner) (P true s))
  /-- The local frame maps are uniformly bounded in this patch. -/
  bounded : ∃ B ≥ (0 : ℝ), ∀ z ∈ region ∩ Floer.openStrip,
    ‖intoModel z‖ ≤ B ∧ ‖outOfModel z‖ ≤ B
  /-- The derivatives obey the actual longitudinal decay bound. -/
  jetDecay : ∃ C ≥ (0 : ℝ), ∀ z ∈ region ∩ Floer.openStrip,
    ‖fderiv ℝ intoModel z‖ ≤ C * Real.exp (-κ * |z.1|) ∧
      ‖fderiv ℝ outOfModel z‖ ≤ C * Real.exp (-κ * |z.1|)

/-- The actual weighted operator is Fredholm for every sufficiently small
nonnegative weight. The proof constructs the cutoff and exact patch data from
the subordinate scalar cover and the displayed ordinary geometric frame fields. -/
theorem exists_smallWeight_isFredholm_blockStripJetOperator_of_localFrames
    {t : ℝ} {ι : Type} [Fintype ι] (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (P : PlaneField) (J S : Point → Endomorphism) (M : Lp Symbol ∞ μStrip)
    (hM : ∀ᵐ z ∂μStrip, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hJ : ContinuousOn J Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    (hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖J z‖ ≤ L)
    (κ : ℝ) (hκ : 0 < κ)
    (hSd : ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|))
    (F : ι → BlockStripLocalCornerFrame (t := t) P J κ)
    (φ : ι → Point → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφsupport : ∀ i, tsupport (φ i) ⊆ (F i).region)
    (hcover : ∀ z ∈ Floer.closedStrip, ∃ i, φ i z ≠ 0)
    (leftIndex rightIndex : ι) (R : ℝ)
    (hleft : ∀ z ∈ Floer.openStrip, z.1 < -R → ∀ i ≠ leftIndex, z ∉ tsupport (φ i))
    (hright : ∀ z ∈ Floer.openStrip, R < z.1 → ∀ i ≠ rightIndex, z ∉ tsupport (φ i)) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε → (blockStripJetOperator δ P 4 M).IsFredholm := by
  classical
  obtain ⟨χ, hχ, hpart, hχb, hχd⟩ :=
    exists_normalized_strip_cutoffs_with_derivative_decay φ hφ hcover leftIndex rightIndex R κ hκ
      hleft hright
  obtain ⟨L, hL, hJb⟩ := hJb
  obtain ⟨Cs, hCs, hSd⟩ := hSd
  have hpatch (i : ι) : ∃ G : BlockStripCornerPatch (t := t) P J S,
      ∀ z ∈ Floer.closedStrip, ∀ v,
        G.outOfModel.toFun z (G.intoModel.toFun z v) = (χ i z)^2 • v := by
    let F₀ := F i
    obtain ⟨Bi, hBi, hFib⟩ := F₀.bounded
    obtain ⟨Ci, hCi, hFid⟩ := F₀.jetDecay
    obtain ⟨Ki, hKi, hχdi⟩ := hχd i
    let C := max Cs Ci
    let L' := max L ‖cornerPrincipalField F₀.corner 0‖
    have hAD (z : Point) (hz : z ∈ F₀.region ∩ Floer.openStrip) :
        ‖fderiv ℝ F₀.intoModel z‖ ≤ C * Real.exp (-κ * |z.1|) ∧
        ‖fderiv ℝ F₀.outOfModel z‖ ≤ C * Real.exp (-κ * |z.1|) := by
      have h := hFid z hz
      have hle : Ci * Real.exp (-κ * |z.1|) ≤ C * Real.exp (-κ * |z.1|) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
      exact ⟨h.1.trans hle, h.2.trans hle⟩
    have hJL (z : Point) (hz : z ∈ Floer.openStrip) :
        ‖J z‖ ≤ L' ∧ ‖cornerPrincipalField F₀.corner z‖ ≤ L' :=
      ⟨(hJb z hz).trans (le_max_left _ _), le_max_right _ _⟩
    have hSC (z : Point) (hz : z ∈ Floer.openStrip) : ‖S z‖ ≤ C * Real.exp (-κ * |z.1|) :=
      (hSd z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    obtain ⟨G, -, hG⟩ := exists_blockStripCornerPatch_of_endCutoff F₀.corner
      P J S hJ hS F₀.regionOpen (χ i) (hχ i).1 ((hχ i).2.trans (hφsupport i))
      F₀.intoModel F₀.outOfModel F₀.intoSmooth F₀.outSmooth
      (fun z hz ↦ (F₀.inverse z hz).1) (fun z hz ↦ (F₀.inverse z hz).2)
      F₀.principal F₀.intoPlanes F₀.outPlanes hBi
      (show 0 ≤ C from hCs.trans (le_max_left _ _)) hKi
      (show 0 ≤ L' from hL.trans (le_max_left _ _)) hκ
      (fun z hz ↦ hχb i z (Ioo_subset_Icc_self hz)) hχdi hFib hAD hJL hSC
    exact ⟨G, hG⟩
  choose G hG using hpatch
  have hpointwise : ∀ᵐ z ∂μStrip, ∀ v : V,
      ∑ i, (G i).outOfModel.toFun z ((G i).intoModel.toFun z v) = v := by
    filter_upwards [stripOpen_ae] with z hz
    intro v
    have hz' : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
    rw [Finset.sum_congr rfl (fun i _ ↦ hG i z hz' v), ← Finset.sum_smul, hpart z hz', one_smul]
  exact exists_smallWeight_isFredholm_blockStripJetOperator_of_cornerPatches
    ht0 ht P J S M hM G hpointwise

end JainFirst.Native.Slice.Block

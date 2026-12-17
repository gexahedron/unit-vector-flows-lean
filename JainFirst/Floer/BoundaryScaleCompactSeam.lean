module

public import JainFirst.Floer.BoundaryScaleNeckContraction
import Mathlib.Topology.MetricSpace.Thickening
import all JainFirst.Floer.StripClassCore

/-!
# Construct the actual compact-strip cutoff around a finite seam

If the original map on a compact physical seam lies in the true small
boundary chart, a metric thickening gives a continuous cutoff supported
strictly away from the opposite label and the two exterior chords. Thus
one can impose the exact node value on the seam by the genuine homotopy,
without supplying an artificial collar or an independently chosen cutoff.
-/

public noncomputable section

open Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- The actual strictly interior region where a lower patch chart can be
used, while allowing its retained lower boundary at time zero. -/
@[expose] def lowerPatchChartRegion {M : Type} [MetricSpace M] (f : C(Square, M)) (q : M) (δ : ℝ) : Set Square :=
  {z | (0 : ℝ) < z.1.val ∧ z.1.val < 1 ∧ z.2.val < 1 ∧ f z ∈ ball q δ}

private theorem isOpen_lowerPatchChartRegion {M : Type} [MetricSpace M]
    (f : C(Square, M)) (q : M) (δ : ℝ) : IsOpen (lowerPatchChartRegion f q δ) :=
  (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
    ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).inter
        (isOpen_ball.preimage f.continuous)))

/-- A compact seam actually in the small lower patch chart becomes exactly
constant under an explicit labelled end-fixing deformation. No cutoff or
class equality is assumed. The proof makes no holomorphic gluing claim. -/
theorem exists_signedSquare_lower_compactSeam_contraction {M : Type} [MetricSpace M]
    {L₀ L₁ : Set M} (f : C(Square, M))
    (hf₀ : ∀ s, f (s,0) ∈ L₀) (hf₁ : ∀ s, f (s,1) ∈ L₁)
    {q : M} {δ : ℝ} (T : C(CI × ball q δ, M))
    (hT₀ : ∀ x, T (0,x) = x.val) (hT₁ : ∀ x, T (1,x) = q)
    (hTL : ∀ τ x, x.val ∈ L₀ → T (τ,x) ∈ L₀)
    (A : Set Square) (hA : IsCompact A) (hAn : A.Nonempty)
    (hAU : A ⊆ lowerPatchChartRegion f q δ) :
    ∃ (g : C(Square,M)) (hg₀ : ∀ s, g (s,0) ∈ L₀) (hg₁ : ∀ s, g (s,1) ∈ L₁),
      (∀ z ∉ lowerPatchChartRegion f q δ, g z = f z) ∧ (∀ z ∈ A, g z = q) ∧
      signedSquareClass (stripLabels L₀ L₁) false true f hf₀ hf₁ =
        signedSquareClass (stripLabels L₀ L₁) false true g hg₀ hg₁ := by
  obtain ⟨r, hr, hR⟩ := hA.exists_thickening_subset_open (isOpen_lowerPatchChartRegion f q δ) hAU
  let ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  let K := {z : Square | infDist z A ≤ ρ}
  let V := {z : Square | ρ ≤ infDist z A}
  have hK : IsClosed K := isClosed_le (continuous_infDist_pt A) continuous_const
  have hV : IsClosed V := isClosed_le continuous_const (continuous_infDist_pt A)
  have hCover : K ∪ V = univ := by
    ext z
    simp only [mem_union, mem_univ, iff_true]
    exact le_total (infDist z A) ρ
  have hKU : K ⊆ lowerPatchChartRegion f q δ := fun z hz ↦ hR <|
    (mem_thickening_iff_infDist_lt hAn).2 (hz.trans_lt (half_lt_self hr))
  let b (z : Square) := max 0 (1 - infDist z A / ρ)
  have hb (z : Square) : b z ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg infDist_nonneg hρ.le))⟩
  have hbc : Continuous b := continuous_const.max
    (continuous_const.sub ((continuous_infDist_pt A).div_const ρ))
  let θ : C(Square,CI) := ⟨fun z ↦ ⟨b z, hb z⟩, hbc.subtype_mk hb⟩
  have hVzero (z : Square) (hz : z ∈ V) : θ z = 0 := by
    apply Subtype.ext
    change ρ ≤ infDist z A at hz
    change max 0 (1 - infDist z A / ρ) = 0
    exact max_eq_left (sub_nonpos.2 ((le_div_iff₀ hρ).2 (by simpa only [one_mul] using hz)))
  have hZero (z : Square) (hz : z ∉ lowerPatchChartRegion f q δ) : θ z = 0 := by
    apply hVzero z
    have H : z ∉ K := fun h ↦ hz (hKU h)
    change ¬ infDist z A ≤ ρ at H
    exact le_of_not_ge H
  have hLeft (t : CI) : θ (0,t) = 0 := by
    apply hZero
    intro H
    have h : (0 : ℝ) < (((0 : CI) : ℝ)) := H.1
    simp at h
  have hRight (t : CI) : θ (1,t) = 0 := by
    apply hZero
    intro H
    have h : (((1 : CI) : ℝ)) < (1 : ℝ) := H.2.1
    simp at h
  have hUpper (s : CI) : θ (s,1) = 0 := by
    apply hZero
    intro H
    have h : (((1 : CI) : ℝ)) < (1 : ℝ) := H.2.2.1
    simp at h
  obtain ⟨g, hg₀, hg₁, hUnchanged, hNode, hClass⟩ := exists_signedSquare_lower_patch_neck_contraction
    f hf₀ hf₁ T hT₀ hT₁ hTL K V hK hV hCover (fun _ hz ↦ (hKU hz).2.2.2) θ hVzero hLeft hRight hUpper
  refine ⟨g, hg₀, hg₁, fun z hz ↦ hUnchanged z (hZero z hz), ?_, hClass⟩
  intro z hz
  apply hNode
  apply Subtype.ext
  change max 0 (1 - infDist z A / ρ) = 1
  simp [infDist_zero_of_mem hz]

end JainFirst.Floer

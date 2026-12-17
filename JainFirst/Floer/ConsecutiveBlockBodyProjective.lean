module

public import JainFirst.Floer.ConsecutiveBlockBodySupport
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios
import all JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
import all JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask

/-! The body profile has a smooth projective model on every noncollapsed block of the limit. -/

open Complex Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice ProjectiveBlock

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- The exterior guard times the compact bump in the block's dimensionless coordinate. -/
def projectiveBlockBodyWeight (u : Fin n → ℂ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℝ :=
  projectiveNeighborFactor u B w B.leftNeighbor * projectiveNeighborFactor u B w B.rightNeighbor *
    blockCoreBump (projectiveBlockCoreCoordinate u B w)

theorem projectiveBlockBodyWeight_mem_Icc (u : Fin n → ℂ) (B : ConsecutiveMarkBlock n) (w : ℂ) :
    projectiveBlockBodyWeight u B w ∈ Icc 0 1 := by
  have hNeighbor (j : Option (Fin n)) : projectiveNeighborFactor u B w j ∈ Icc 0 1 := by
    cases j with
    | none => exact ⟨zero_le_one,le_rfl⟩
    | some i => exact ⟨cutOff_nonneg _ _ _,cutOff_le_one _ _ _⟩
  have hBump : blockCoreBump (projectiveBlockCoreCoordinate u B w) ∈ Icc 0 1 :=
    ⟨cutOff_nonneg _ _ _,cutOff_le_one _ _ _⟩
  have hMul {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a * b ∈ Icc 0 1 :=
    ⟨mul_nonneg ha.1 hb.1,(mul_le_mul_of_nonneg_right ha.2 hb.1).trans
      (by simpa only [one_mul] using hb.2)⟩
  exact hMul (hMul (hNeighbor B.leftNeighbor) (hNeighbor B.rightNeighbor)) hBump

theorem projectiveBlockBodyWeight_real (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ)
    (hx : StrictMono x) :
    projectiveBlockBodyWeight (fun j ↦ realBoundaryPoint (x j)) B w = blockBodyWeight x B w := by
  have hNeighbor (j : Option (Fin n)) (h : ∀ i, j = some i → i ≠ B.first) :
      projectiveNeighborFactor (fun j ↦ realBoundaryPoint (x j)) B w j = neighborFactor x B w j := by
    cases j with
    | none => rfl
    | some i =>
      simp only [projectiveNeighborFactor,neighborFactor,Option.elim_some,ConsecutiveMarkBlock.radiusSq,
        exteriorRatio_real w (x B.first) (x i) (hx.injective.ne (h i rfl).symm)]
  simp only [projectiveBlockBodyWeight,blockBodyWeight,blockExteriorWeight,projectiveBlockCoreCoordinate_real,
    hNeighbor _ (fun _ h ↦ B.neighbor_ne_first (Or.inl h)),
    hNeighbor _ (fun _ h ↦ B.neighbor_ne_first (Or.inr h))]

/-- The complex dimensionless coordinate is smooth as soon as the two projective anchors differ. -/
theorem projectiveBlockCoreCoordinate_contDiffAt (B : ConsecutiveMarkBlock n)
    {p : (Fin n → ℂ) × ℂ} (h : p.1 B.first ≠ p.1 B.last) :
    ContDiffAt ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ projectiveBlockCoreCoordinate q.1 B q.2) p := by
  have hX (j : Fin n) : ContDiff ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ q.1 j) :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) j).comp contDiff_fst
  have hR : ContDiff ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ radialDiff q.2 (q.1 B.first)) :=
    contDiff_radialDiff.comp (contDiff_snd.prodMk (hX B.first))
  have hD : ContDiff ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ denominator (q.1 B.last)) :=
    contDiff_denominator.comp (hX B.last)
  have hM : ContDiff ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ markDiff (q.1 B.first) (q.1 B.last)) :=
    contDiff_markDiff.comp ((hX B.first).prodMk (hX B.last))
  exact UnaryStrip.contDiffAt_complex_div (hR.mul hD).contDiffAt hM.contDiffAt (markDiff_ne h)

/-- Smoothness of the body weight allows escaped exterior neighbors at the output. -/
theorem projectiveBlockBodyWeight_contDiffAt (B : ConsecutiveMarkBlock n)
    {p : (Fin n → ℂ) × ℂ} (h : p.1 B.first ≠ p.1 B.last)
    (hN : ∀ j, B.IsNeighbor j → p.1 B.first ≠ p.1 j) :
    ContDiffAt ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ projectiveBlockBodyWeight q.1 B q.2) p := by
  have hX (j : Fin n) : ContDiff ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ q.1 j) :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) j).comp contDiff_fst
  let F (j : Fin n) (q : (Fin n → ℂ) × ℂ) := (q.2,q.1 B.first,q.1 j)
  have hF (j : Fin n) : ContDiff ℝ ∞ (F j) :=
    contDiff_snd.prodMk ((hX B.first).prodMk (hX j))
  have hUpper (j : Option (Fin n)) (hj : ∀ i, j = some i → p.1 B.first ≠ p.1 i) :
      ContDiffAt ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ projectiveNeighborFactor q.1 B q.2 j) p := by
    cases j with
    | none => exact contDiffAt_const
    | some i =>
      exact (cutOff_contDiff _ _).contDiffAt.comp p
        ((contDiffAt_exteriorRatio (p := F i p) (hj i rfl)).comp p (hF i).contDiffAt)
  exact ((hUpper _ (fun _ he ↦ hN _ (Or.inl he))).mul (hUpper _ (fun _ he ↦ hN _ (Or.inr he)))).mul
    (blockCoreBump_contDiff.contDiffAt.comp p (projectiveBlockCoreCoordinate_contDiffAt B h))

variable {O : Type} {m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → Domain (n+1)} {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism}
  {π : Fin (n+2) → Fin (m+2)} (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "u" => componentProjectiveMarks d π
local notation "L" => componentLimit_blockLayout hm hφ
local notation "E" => ComponentBlockLayout.expandBlock L
local notation "x" => finiteCoordinate d

variable (B : ConsecutiveMarkBlock (m+1))

theorem componentLimit_projectiveBlockCoreCoordinate_eq (w : ℂ) :
    projectiveBlockCoreCoordinate u (E B) w = blockCoreCoordinate x B w := by
  have h := projectiveBlockCoreCoordinate_real x B w
  unfold projectiveBlockCoreCoordinate at h ⊢
  rw [componentLimit_expandedBlock_first_mark hm hφ B,componentLimit_expandedBlock_last_mark hm hφ B]
  exact h

/-- The reference body mask keeps both actual neighboring components and the correct source coordinate. -/
theorem componentLimit_projectiveBlockBodyWeight_eq (w : ℂ) :
    projectiveBlockBodyWeight u (E B) w = blockBodyWeight x B w := by
  have hl : projectiveNeighborFactor u (E B) w (E B).leftNeighbor =
      neighborFactor x B w B.leftNeighbor :=
    blockNeighborFactor_eq_of_cluster hm hφ B w _ _
      (fun _ h ↦ componentLimit_expandBlock_leftNeighbor hm hφ B h)
      (fun _ h ↦ ⟨B.neighbor_ne_first (Or.inl h),expandedBlock_leftNeighbor_exists hm hφ B h⟩)
  have hr : projectiveNeighborFactor u (E B) w (E B).rightNeighbor =
      neighborFactor x B w B.rightNeighbor :=
    blockNeighborFactor_eq_of_cluster hm hφ B w _ _
      (fun _ h ↦ componentLimit_expandBlock_rightNeighbor hm hφ B h)
      (fun _ h ↦ ⟨B.neighbor_ne_first (Or.inr h),expandedBlock_rightNeighbor_exists hm hφ B h⟩)
  unfold projectiveBlockBodyWeight blockBodyWeight blockExteriorWeight
  rw [hl,hr,componentLimit_projectiveBlockCoreCoordinate_eq hm hφ B]

theorem componentLimit_projectiveBlockBody_guards (hB : B.first ≠ B.last)
    (w : ℂ) (hw : w ≠ (x B.first : ℂ)) :
    u (E B).first ≠ u (E B).last ∧
      ∀ j, (E B).IsNeighbor j → u (E B).first ≠ u j := by
  refine ⟨?_,(componentLimit_projectiveBlockMask_guards hm hφ B w hw).2.2⟩
  rw [componentLimit_expandedBlock_first_mark hm hφ B,componentLimit_expandedBlock_last_mark hm hφ B]
  exact DomainTree.realBoundaryPoint_injective.ne ((coordinate_strictMono d).injective.ne hB)

end JainFirst.NativeInterface.V2


module

public import JainFirst.Floer.ConsecutiveMarkBlockMasks
public import JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios
import JainFirst.NativeInterface.V2.AffineRealMarkSides

/-! The actual scalar block mask in the finite projective marking data,
with smoothly removable escaped exterior neighbors. -/

open Complex Filter
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open ProjectiveBlock

variable {n : ℕ}

def projectiveNeighborFactor (u : Fin n → ℂ) (B : ConsecutiveMarkBlock n)
    (w : ℂ) (j : Option (Fin n)) : ℝ :=
  j.elim 1 (fun i ↦ cutOff (((4 : ℝ) / 9) ^ 2) (((1 : ℝ) / 2) ^ 2)
    (exteriorRatio w (u B.first) (u i)))

/-- The same radial mask evaluated by homogeneous mark differences. -/
def projectiveBlockMask (u : Fin n → ℂ) (B : ConsecutiveMarkBlock n) (w : ℂ) : ℝ :=
  cutOff (((8 : ℝ) / 15) ^ 2) (((2 : ℝ) / 3) ^ 2) (widthRatio w (u B.first) (u B.last)) *
    projectiveNeighborFactor u B w B.leftNeighbor * projectiveNeighborFactor u B w B.rightNeighbor

theorem projectiveBlockMask_real (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (w : ℂ)
    (hx : StrictMono x) (hw : w ≠ (x B.first : ℂ)) :
    projectiveBlockMask (fun j ↦ realBoundaryPoint (x j)) B w = blockMask x B w := by
  have hNeighbor (j : Option (Fin n)) (h : ∀ i, j = some i → i ≠ B.first) :
      projectiveNeighborFactor (fun j ↦ realBoundaryPoint (x j)) B w j = neighborFactor x B w j := by
    cases j with
    | none => rfl
    | some i =>
      simp only [projectiveNeighborFactor,neighborFactor,Option.elim_some,ConsecutiveMarkBlock.radiusSq,
        exteriorRatio_real w (x B.first) (x i) (hx.injective.ne (h i rfl).symm)]
  unfold projectiveBlockMask blockMask widthFactor
  rw [widthRatio_real w _ _ hw,
    hNeighbor _ (fun _ h ↦ B.neighbor_ne_first (Or.inl h)),
    hNeighbor _ (fun _ h ↦ B.neighbor_ne_first (Or.inr h))]
  rfl

theorem projectiveBlockMask_contDiffAt (B : ConsecutiveMarkBlock n)
    {p : (Fin n → ℂ) × ℂ}
    (hr : radialDiff p.2 (p.1 B.first) ≠ 0) (hLast : p.1 B.last ≠ 1)
    (hN : ∀ j, B.IsNeighbor j → p.1 B.first ≠ p.1 j) :
    ContDiffAt ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ projectiveBlockMask q.1 B q.2) p := by
  have hX (j : Fin n) : ContDiff ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ q.1 j) :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) j).comp contDiff_fst
  let F (j : Fin n) (q : (Fin n → ℂ) × ℂ) := (q.2,q.1 B.first,q.1 j)
  have hF (j : Fin n) : ContDiff ℝ ∞ (F j) :=
    contDiff_snd.prodMk ((hX B.first).prodMk (hX j))
  have hLower : ContDiffAt ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦
      cutOff (((8 : ℝ) / 15) ^ 2) (((2 : ℝ) / 3) ^ 2) (widthRatio q.2 (q.1 B.first) (q.1 B.last))) p :=
    (cutOff_contDiff _ _).contDiffAt.comp p
      ((contDiffAt_widthRatio (p := F B.last p) hr hLast).comp p (hF B.last).contDiffAt)
  have hUpper (j : Option (Fin n)) (h : ∀ i, j = some i → p.1 B.first ≠ p.1 i) :
      ContDiffAt ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ projectiveNeighborFactor q.1 B q.2 j) p := by
    cases j with
    | none => exact contDiffAt_const
    | some i =>
      exact (cutOff_contDiff _ _).contDiffAt.comp p
        ((contDiffAt_exteriorRatio (p := F i p) (h i rfl)).comp p (hF i).contDiffAt)
  exact (hLower.mul (hUpper _ (fun _ h ↦ hN _ (Or.inl h)))).mul
    (hUpper _ (fun _ h ↦ hN _ (Or.inr h)))

theorem projectiveNeighborFactor_output {u : Fin n → ℂ} (B : ConsecutiveMarkBlock n)
    (w : ℂ) (j : Fin n) (hj : u j = 1) : projectiveNeighborFactor u B w (some j) = 1 := by
  simp only [projectiveNeighborFactor,Option.elim_some,hj,exteriorRatio_output]
  exact cutOff_one (by norm_num) (by norm_num)

theorem eventually_projectiveNeighborFactor_eq_one {u : Fin n → ℂ} (B : ConsecutiveMarkBlock n)
    (w : ℂ) (j : Fin n) (hj : u j = 1) (hFirst : u B.first ≠ 1) :
    ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 (u,w), projectiveNeighborFactor q.1 B q.2 (some j) = 1 := by
  let F (q : (Fin n → ℂ) × ℂ) := (q.2,q.1 B.first,q.1 j)
  have hF : Continuous F := continuous_snd.prodMk
    (((continuous_apply B.first).comp continuous_fst).prodMk ((continuous_apply j).comp continuous_fst))
  have h0 : exteriorRatio w (u B.first) (u j) = 0 := hj ▸ exteriorRatio_output _ _
  have hNe : u B.first ≠ u j := by rwa [hj]
  have hC := (contDiffAt_exteriorRatio (p := F (u,w)) hNe).continuousAt.comp hF.continuousAt
  have hT : Tendsto (fun q : (Fin n → ℂ) × ℂ ↦ exteriorRatio q.2 (q.1 B.first) (q.1 j))
      (𝓝 (u,w)) (𝓝 0) := by
    change Tendsto (fun q : (Fin n → ℂ) × ℂ ↦ exteriorRatio q.2 (q.1 B.first) (q.1 j))
      (𝓝 (u,w)) (𝓝 (exteriorRatio w (u B.first) (u j))) at hC
    rwa [h0] at hC
  filter_upwards [hT.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < ((4 / 9 : ℝ)^2)))] with q hq
  exact cutOff_one (by norm_num) hq.le

end JainFirst.NativeInterface.V2

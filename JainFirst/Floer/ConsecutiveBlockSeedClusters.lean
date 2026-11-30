module

public import JainFirst.Floer.ConsecutiveBlockSeedProjective
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
import all JainFirst.Floer.ConsecutiveBlockSeedProjective
import all JainFirst.Floer.ConsecutiveBlockSeedSelector
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.NativeInterface.V2.ConsecutiveBlockClusterReadback
import all JainFirst.NativeInterface.V2.AffineRealMarkSides

/-! The nonzero factors of an arity seed are exactly the gaps between limiting clusters. -/

public noncomputable section

open Complex Function Set
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace ComponentBlockLayout

variable {n m : ℕ} (L : ComponentBlockLayout n m)

private def firstNat : ℕ ↪ ℕ where
  toFun j := if h : j < m+1 then (L.first ⟨j,h⟩).val else n+1+j
  inj' := by
    intro i j h
    by_cases hi : i < m+1
    · by_cases hj : j < m+1
      · simp only [hi,hj,dite_true] at h
        exact congrArg Fin.val (L.first_strictMono.injective (Fin.ext h))
      · simp only [hi,hj,dite_true,dite_false] at h
        have hn := (L.first ⟨i,hi⟩).isLt
        omega
    · by_cases hj : j < m+1
      · simp only [hi,hj,dite_true,dite_false] at h
        have hn := (L.first ⟨j,hj⟩).isLt
        omega
      · simp only [hi,hj,dite_false] at h
        omega

private theorem firstNat_apply {j : ℕ} (hj : j < m+1) : L.firstNat j = (L.first ⟨j,hj⟩).val := by
  change (if h : j < m+1 then (L.first ⟨j,h⟩).val else n+1+j) = _
  rw [dite_eq_left hj]

end ComponentBlockLayout

variable {O : Type} {n m : ℕ} {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → Domain (n+1)} {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism}
  {π : Fin (n+2) → Fin (m+2)} (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "L" => componentLimit_blockLayout hm hφ
local notation "u" => componentProjectiveMarks d π
local notation "E" => ComponentBlockLayout.expandBlock L

private theorem cluster_in_expandedBlock (B : ConsecutiveMarkBlock (m+1)) {j : Fin (n+1)}
    (hj : j ∈ Icc (E B).first (E B).last) :
    ∃ i ∈ Icc B.first B.last, (L).first i ≤ j ∧ j ≤ (L).last i ∧ π j.succ = i.succ := by
  have hj₁ : (L).first B.first ≤ j := hj.1
  have hj₂ : j ≤ (L).last B.last := hj.2
  rcases Fin.eq_zero_or_eq_succ (π j.succ) with h₀ | ⟨i,hi⟩
  · rcases (componentLimit_finiteMark_maps_output_iff hm hφ j).mp h₀ with hb | hb
    · exact (hb.not_ge (((L).first_strictMono.monotone (Fin.zero_le B.first)).trans hj₁)).elim
    · exact (hb.not_ge (hj₂.trans ((L).last_strictMono.monotone (Fin.le_last B.last)))).elim
  have hi' := (componentLimit_mem_finiteClusterIndices_iff hm hφ i j).mp (mem_finiteClusterIndices.mpr hi)
  refine ⟨i,⟨?_,?_⟩,hi'.1,hi'.2,hi⟩
  · by_contra h
    exact ((hi'.2.trans_lt ((L).separated i B.first (lt_of_not_ge h))).not_ge hj₁)
  · by_contra h
    exact ((((L).separated B.last i (lt_of_not_ge h)).trans_le hi'.1).not_ge hj₂)

private theorem coordinate_of_cluster (B : ConsecutiveMarkBlock (m+1)) {j : Fin (n+1)} {i : Fin (m+1)}
    (hj : j ∈ Icc (E B).first (E B).last) (h : π j.succ = i.succ) :
    projectiveBlockSeedCoordinates (E B) u j = finiteCoordinate d i := by
  apply projectiveBlockSeedCoordinates_eq_of_mark (E B) hj
  rw [componentProjectiveMarks,h,outputFrame_input]

/-- Every framed mark inside a surviving block has a finite projective coordinate. -/
theorem componentLimit_seed_blockMarks_finite (B : ConsecutiveMarkBlock (m+1))
    (j : Fin (n+1)) (hj : j ∈ Icc (E B).first (E B).last) : u j ≠ 1 := by
  obtain ⟨i,_,_,_,hi⟩ := cluster_in_expandedBlock hm hφ B hj
  rw [componentProjectiveMarks,hi,outputFrame_input]
  exact realBoundaryPoint_ne_one _

theorem componentLimit_seed_blockWidth (B : ConsecutiveMarkBlock (m+1)) :
    (E B).width (projectiveBlockSeedCoordinates (E B) u) = B.width (finiteCoordinate d) := by
  unfold ConsecutiveMarkBlock.width
  rw [projectiveBlockSeedCoordinates_eq_of_mark (E B) ⟨(E B).first_le_last,le_rfl⟩
    (componentLimit_expandedBlock_last_mark hm hφ B),
    projectiveBlockSeedCoordinates_eq_of_mark (E B) ⟨le_rfl,(E B).first_le_last⟩
      (componentLimit_expandedBlock_first_mark hm hφ B)]

set_option maxHeartbeats 2500000 in
/-- At the projective limit, intracluster factors vanish and the surviving gaps give the same selector. -/
theorem componentLimit_projectiveBlockSeedSelector_eq (r : ℕ) (B : ConsecutiveMarkBlock (m+1)) :
    projectiveBlockSeedSelector r (E B) u = blockSeedSelector r (finiteCoordinate d) B := by
  let x := finiteCoordinate d
  let C := E B
  let y := projectiveBlockSeedCoordinates C u
  let f := (L).firstNat
  have hWidth : C.width y = B.width x := componentLimit_seed_blockWidth hm hφ B
  change blockSeedSelector r y C = blockSeedSelector r x B
  apply blockSeedSelector_reindex r B C x y f
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
    obtain ⟨hL,hR⟩ := Finset.mem_Ioc.mp hk
    have hkN : k < m+1 := hR.trans_lt B.last.isLt
    let i : Fin (m+1) := ⟨k,hkN⟩
    have hLo : B.first < i := hL
    have hHi : i ≤ B.last := hR
    rw [show f k = ((L).first i).val from (L).firstNat_apply hkN]
    exact Finset.mem_Ioc.mpr ⟨(L).first_strictMono hLo,
      ((L).first_strictMono.monotone hHi).trans ((L).first_le_last B.last)⟩
  · intro j hj
    obtain ⟨hL,hR⟩ := Finset.mem_Ioc.mp hj
    have hFin : j < m+1 := hR.trans_lt B.last.isLt
    have hP : j-1 < m+1 := by omega
    let i : Fin (m+1) := ⟨j,hFin⟩
    let p : Fin (m+1) := ⟨j-1,hP⟩
    let k := (L).first i
    let k₀ := (L).last p
    have hp₁ : B.first ≤ p := by change B.first.val ≤ j-1; omega
    have hp₂ : p ≤ B.last := by change j-1 ≤ B.last.val; omega
    have hi₁ : B.first ≤ i := by change B.first.val ≤ j; omega
    have hi₂ : i ≤ B.last := hR
    have hPast : p.val+1 = i.val := by change j-1+1 = j; omega
    have hAdj : k₀.val+1 = k.val := (L).adjacent p i hPast
    have hF : f j = k.val := (L).firstNat_apply hFin
    have hPrev : k.val-1 = k₀.val := by omega
    have hk : k ∈ Icc C.first C.last :=
      ⟨(L).first_strictMono.monotone hi₁,((L).first_strictMono.monotone hi₂).trans ((L).first_le_last B.last)⟩
    have hk₀ : k₀ ∈ Icc C.first C.last :=
      ⟨((L).first_strictMono.monotone hp₁).trans ((L).first_le_last p),(L).last_strictMono.monotone hp₂⟩
    have hI : y k = x i := coordinate_of_cluster hm hφ B hk
      (cluster_firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) i)
    have hP₀ : y k₀ = x p := coordinate_of_cluster hm hφ B hk₀
      (cluster_lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) p)
    have hAt : blockMarkAt y k.val = x i := by rw [blockMarkAt,dite_eq_left k.isLt]; exact hI
    have hAt₀ : blockMarkAt y k₀.val = x p := by rw [blockMarkAt,dite_eq_left k₀.isLt]; exact hP₀
    have hAi : blockMarkAt x j = x i := by rw [blockMarkAt,dite_eq_left hFin]
    have hAp : blockMarkAt x (j-1) = x p := by rw [blockMarkAt,dite_eq_left hP]
    simp only [blockGapWeight,hF,hPrev,hAt,hAt₀,hWidth,hAi,hAp]
  · intro j hj hOut
    obtain ⟨hL,hR⟩ := Finset.mem_Ioc.mp hj
    have hN : j < n+1 := hR.trans_lt C.last.isLt
    let a : Fin (n+1) := ⟨j,hN⟩
    have ha : a ∈ Icc C.first C.last := ⟨Nat.le_of_lt hL,hR⟩
    obtain ⟨i,hi,hFirst,hLast,hπ⟩ := cluster_in_expandedBlock hm hφ B ha
    have hStrict : (L).first i < a := lt_of_le_of_ne hFirst (fun he ↦ by
      have hiL : B.first < i := by
        apply (L).first_strictMono.lt_iff_lt.mp
        rw [he]
        exact hL
      apply hOut
      refine Finset.mem_map.mpr ⟨i.val,Finset.mem_Ioc.mpr ⟨hiL,hi.2⟩,?_⟩
      rw [show f i.val = ((L).first i).val from (L).firstNat_apply i.isLt,he])
    have hP : j-1 < n+1 := by omega
    let a₀ : Fin (n+1) := ⟨j-1,hP⟩
    have hPred₁ : (L).first i ≤ a₀ := by change ((L).first i).val ≤ j-1; exact Nat.le_sub_one_of_lt hStrict
    have hPred₂ : a₀ ≤ (L).last i := (show a₀ ≤ a from Nat.sub_le _ _).trans hLast
    have ha₀ : a₀ ∈ Icc C.first C.last :=
      ⟨((L).first_strictMono.monotone hi.1).trans hPred₁,hPred₂.trans ((L).last_strictMono.monotone hi.2)⟩
    have hπ₀ := mem_finiteClusterIndices.mp ((componentLimit_mem_finiteClusterIndices_iff hm hφ i a₀).mpr ⟨hPred₁,hPred₂⟩)
    have h1 : blockMarkAt y j = x i := by
      rw [blockMarkAt,dite_eq_left hN]
      exact coordinate_of_cluster hm hφ B ha hπ
    have h0 : blockMarkAt y (j-1) = x i := by
      rw [blockMarkAt,dite_eq_left hP]
      exact coordinate_of_cluster hm hφ B ha₀ hπ₀
    simp only [blockGapWeight,h1,h0,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div]

theorem componentLimit_projectiveBlockSeedSelector_contDiffAt (r : ℕ) (B : ConsecutiveMarkBlock (m+1))
    (hB : B.first ≠ B.last) : ContDiffAt ℝ ∞ (projectiveBlockSeedSelector r (E B)) u := by
  apply projectiveBlockSeedSelector_contDiffAt r (E B) (componentLimit_seed_blockMarks_finite hm hφ B)
  rw [componentLimit_seed_blockWidth hm hφ B,ConsecutiveMarkBlock.width]
  exact sub_ne_zero.mpr ((coordinate_strictMono d).injective.ne (Ne.symm hB))

end JainFirst.NativeInterface.V2

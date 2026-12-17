module

public import JainFirst.NativeInterface.V2.SingleComponentClusterBlocks
public import JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.TreeLimitMarkClusters
import all JainFirst.NativeInterface.V2.ComponentLabels
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.Floer.V5.Cards.ClassInvariantDomains
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Disc

/-! Match a single component's labels to the actual parent sides between
its ordered clusters. This only uses the given component witness. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

private theorem realBoundaryInterval_isOpen (P : RealBoundaryMarks n) (i : Fin (n+2)) :
    IsOpen (P.interval i) := by
  refine Fin.cases isOpen_Ioi (fun j ↦ ?_) i
  simp only [RealBoundaryMarks.interval, Fin.cases_succ]
  split
  · exact isOpen_Iio
  · exact isOpen_Ioo

private theorem realBoundaryInterval_between (P : RealBoundaryMarks n) (i : Fin (n+2))
    {x y z : ℝ} (hx : x ∈ P.interval i) (hy : y ∈ P.interval i) (h₁ : x < z) (h₂ : z < y) :
    z ∈ P.interval i := by
  cases i using Fin.cases with
  | zero =>
    exact (show P.coordinate (Fin.last n) < x from hx).trans h₁
  | succ j =>
    simp only [RealBoundaryMarks.interval, Fin.cases_succ] at hx hy ⊢
    by_cases h : j.val = 0
    · rw [ite_eq_left h] at hy ⊢
      exact h₂.trans hy
    · rw [ite_eq_right h] at hx hy ⊢
      exact ⟨hx.1.trans h₁, h₂.trans hy.2⟩

private theorem re_inverseCayley_realBoundaryPoint (x : ℝ) :
    (inverseCayley (realBoundaryPoint x)).re = x := by
  change (inverseCayley (cayley (x : ℂ))).re = x
  rw [inverseCayley_cayley (by simp), ofReal_re]

variable {O : Type} {n m : ℕ}
  {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
  {ds : ℕ → Domain (n + 1)} {d : Domain (m + 1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}

private theorem calibration_side_label (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π) {a b : Fin (n+1)} (hab : a < b)
    (ha : π a.succ = (0 : Fin (m+1)).succ) (hb : π b.succ = (Fin.last m).succ)
    (i : Fin (m+2)) (j : Fin (n+2))
    (hInterval : ∀ x, x ∈ (realBoundaryMarks d).interval i → ∀ᶠ k in atTop,
      x ∈ (show RealBoundaryMarks n from ⟨ComponentCalibration.coordinate d (ds k) a b,
        ComponentCalibration.coordinate_strictMono hm d (ds k) hab⟩).interval j) :
    FloerGeometry.sideLabels X j = FloerGeometry.sideLabels Y i := by
  let ψ (k : ℕ) := ComponentCalibration.gauge hm d (ds k) a b hab
  let F (k : ℕ) := ComponentCalibration.affine hm d (ds k) a b hab
  let P (k : ℕ) : RealBoundaryMarks n :=
    ⟨ComponentCalibration.coordinate d (ds k) a b,
      ComponentCalibration.coordinate_strictMono hm d (ds k) hab⟩
  let M := realBoundaryMarks d
  obtain ⟨θ, hlo, hhi⟩ := exists_between (Floer.V5.sideStart_lt d i)
  let z : Circle := Circle.exp θ
  have hz : (z : ℂ) ∈ d.side i := ⟨θ, ⟨hlo,hhi⟩,rfl⟩
  let w (k : ℕ) : Circle := ⟨(ψ k).invFun ((φ k).toFun z),
    (ψ k).symm.boundary ((φ k).boundary z.property)⟩
  have hw' : Tendsto (fun k ↦ (w k : ℂ)) atTop (𝓝 (z : ℂ)) :=
    (ComponentCalibration.relative_reverse_uniform hm hφ hab ha hb).tendsto_at
      (sphere_subset_closedBall z.property)
  have hw : Tendsto w atTop (𝓝 z) := tendsto_subtype_rng.2 hw'
  have hImg := mem_image_of_mem (outputFrame d).toFun hz
  rw [outputFrame_side_eq_image] at hImg
  obtain ⟨x,hx,hxZ⟩ := hImg
  change x ∈ M.interval i at hx
  let t (k : ℕ) := (inverseCayley ((outputFrame d).toFun (w k))).re
  have hW := (DomainTree.outputFrame_toFun_continuous d).continuousAt.tendsto.comp hw'
  change Tendsto (fun k ↦ (outputFrame d).toFun (w k : ℂ)) atTop
    (𝓝 ((outputFrame d).toFun (z : ℂ))) at hW
  rw [← hxZ] at hW
  have hT := (Complex.continuous_re.continuousAt.comp
    (inverseCayley_continuousAt (realBoundaryPoint_ne_one x))).tendsto.comp hW
  change Tendsto t atTop (𝓝 (inverseCayley (realBoundaryPoint x)).re) at hT
  rw [re_inverseCayley_realBoundaryPoint] at hT
  have ht : Tendsto t atTop (𝓝 x) := hT
  have hReal : ∀ᶠ k in atTop, realBoundaryPoint (t k) = (outputFrame d).toFun (w k) := by
    filter_upwards [eventually_mem_side_of_tendsto (tendsto_const_nhds (x := d)) hw hz] with k hk
    have H := mem_image_of_mem (outputFrame d).toFun hk
    rw [outputFrame_side_eq_image] at H
    obtain ⟨s, _,hs⟩ := H
    change realBoundaryPoint ((inverseCayley ((outputFrame d).toFun (w k))).re) = _
    rw [← hs, re_inverseCayley_realBoundaryPoint]
  obtain ⟨ε,hε,hεB⟩ := Metric.isOpen_iff.1 (realBoundaryInterval_isOpen M i) x hx
  let l := x - ε/2
  let r := x + ε/2
  have hl : l ∈ M.interval i := by
    apply hεB
    change dist (x - ε/2) x < ε
    rw [Real.dist_eq, show x - ε/2 - x = -(ε/2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    linarith
  have hr : r ∈ M.interval i := by
    apply hεB
    change dist (x + ε/2) x < ε
    rw [Real.dist_eq, show x + ε/2 - x = ε/2 by ring, abs_of_pos (half_pos hε)]
    linarith
  have hStereo : ∀ᶠ k in atTop, (φ k).toFun z ∈ (ds k).side j := by
    have ht' : ∀ᶠ k in atTop, t k ∈ Ioo l r :=
      ht.eventually (Ioo_mem_nhds (by dsimp [l]; linarith) (by dsimp [r]; linarith))
    filter_upwards [hInterval l hl,hInterval r hr,ht',hReal] with k hkl hkr hkt hek
    have hI : t k ∈ (P k).interval j := realBoundaryInterval_between (P k) j hkl hkr hkt.1 hkt.2
    have hJ := ((P k).mem_interval_iff (m' := realBoundaryMarks (ds k))
      (F k).strictMono_apply (fun i ↦ (ComponentCalibration.affine_coordinate hm d (ds k) a b hab i).symm) j (t k)).2 hI
    have hG := mem_image_of_mem realBoundaryPoint hJ
    rw [← outputFrame_side_eq_image] at hG
    obtain ⟨u,hu,huEq⟩ := hG
    have hA := ComponentCalibration.gauge_forward hm d (ds k) a b hab (t k)
    rw [hek, (outputFrame d).inverse.1 (sphere_subset_closedBall (w k).property)] at hA
    change (outputFrame (ds k)).toFun ((ψ k).toFun ((ψ k).invFun ((φ k).toFun z))) = _ at hA
    rw [(ψ k).inverse.2 ((φ k).mapsTo_closed (sphere_subset_closedBall z.property))] at hA
    have hE := (outputFrame (ds k)).inverse.1.injOn ((ds k).side_subset_surface j hu).1
      ((φ k).mapsTo_closed (sphere_subset_closedBall z.property)) (huEq.trans hA.symm)
    rwa [← hE]
  apply (eventually_const (f := (atTop : Filter ℕ))).mp
  filter_upwards [hStereo,hφ.2.2.2 i (z : ℂ) hz] with k hj hLab
  obtain ⟨j',hj',hl⟩ := hLab
  rwa [side_index_eq (ds k) hj' hj] at hl

/-- For a stable marked-disc component, each side label equals the label on
the actual parent gap just before the corresponding finite cluster. The
wrapped side uses the gap just after the last finite cluster. -/
theorem componentLimit_clusterBoundaryLabels (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π) :
    (∀ i : Fin (m+1),
      X (firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) i).castSucc
        = Y i.castSucc) ∧
    X (lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ) (Fin.last m)).succ
      = Y (Fin.last (m+1)) := by
  let L := firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
  let R := lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
  let a := L 0
  let b := L (Fin.last m)
  have hL (i : Fin (m+1)) : π (L i).succ = i.succ := cluster_firstFiniteClusterIndex _ _ i
  have hR (i : Fin (m+1)) : π (R i).succ = i.succ := cluster_lastFiniteClusterIndex _ _ i
  have ha : π a.succ = (0 : Fin (m+1)).succ := hL 0
  have hb : π b.succ = (Fin.last m).succ := hL (Fin.last m)
  have hab : a < b :=
    (le_lastFiniteClusterIndex _ _ ha).trans_lt
      (componentLimit_lastFiniteClusterIndex_lt_first hφ (by change 0 < m; omega))
  let P (k : ℕ) : RealBoundaryMarks n :=
    ⟨ComponentCalibration.coordinate d (ds k) a b,
      ComponentCalibration.coordinate_strictMono hm d (ds k) hab⟩
  let M := realBoundaryMarks d
  have hFin (j : Fin (n+1)) :
      Tendsto (fun k ↦ (P k).domain.puncture j.succ) atTop (𝓝 (M.domain.puncture (π j.succ))) := by
    simp only [RealBoundaryMarks.puncture_succ]
    have H := ComponentCalibration.realBoundaryPoint_tendsto_cluster hm hφ hab ha hb j
    have hEq (r : Fin (m+2)) : (outputFrame d).toFun (d.puncture r) = M.domain.puncture r := by
      refine Fin.cases ?_ (fun t ↦ ?_) r
      · rw [outputFrame_output, M.puncture_zero]
      · rw [outputFrame_input, M.puncture_succ]
        rfl
    rwa [hEq] at H
  constructor
  · intro i
    have hfirst (f : Fin (n+1)) (hf : f < L i) : π f.succ ≠ i.succ :=
      fun h ↦ hf.not_ge (firstFiniteClusterIndex_le _ _ h)
    exact calibration_side_label hm hφ hab ha hb i.succ (L i).succ
      (fun x hx ↦ RealBoundaryMarks.interval_preceding_first_cluster P M π hFin i (L i) (hL i)
        hfirst hx)
  · let j := R (Fin.last m)
    have hlast (f : Fin (n+1)) (hf : j < f) : π f.succ ≠ (Fin.last m).succ :=
      fun h ↦ hf.not_ge (le_lastFiniteClusterIndex _ _ h)
    have H := calibration_side_label hm hφ hab ha hb 0 (RealBoundaryMarks.sideAfter j)
      (fun x hx ↦ RealBoundaryMarks.interval_after_last_cluster P M π hFin j (hR (Fin.last m)) hlast hx)
    rw [RealBoundaryMarks.sideLabels_sideAfter] at H
    exact H

end JainFirst.NativeInterface.V2

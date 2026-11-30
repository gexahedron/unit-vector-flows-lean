module

public import JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Disc

/-! Calibrate a single witness by its output and its two finite extremal
cluster anchors. The unseen vertex domains need no limit. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

namespace ComponentCalibration

variable {n m : ℕ}

private def width (d : Domain (m + 1)) : ℝ :=
  finiteCoordinate d (Fin.last m) - finiteCoordinate d 0

private theorem width_pos (hm : 1 ≤ m) (d : Domain (m + 1)) : 0 < width d :=
  sub_pos.mpr ((coordinate_strictMono d) (by change 0 < m; omega))

/-- The dilation comparing the two finite anchors of the reference component
with their specified parent marks. -/
def scale (d : Domain (m + 1)) (p : Domain (n + 1)) (i j : Fin (n + 1)) : ℝ :=
  (finiteCoordinate p j - finiteCoordinate p i) / width d

theorem scale_pos (hm : 1 ≤ m) (d : Domain (m + 1)) (p : Domain (n + 1))
    {i j : Fin (n + 1)} (hij : i < j) : 0 < scale d p i j :=
  div_pos (sub_pos.mpr ((coordinate_strictMono p) hij)) (width_pos hm d)

def affine (hm : 1 ≤ m) (d : Domain (m + 1)) (p : Domain (n + 1))
    (i j : Fin (n + 1)) (hij : i < j) : BoundaryAffine :=
  BoundaryAffine.between (scale d p i j) (finiteCoordinate d 0)
    (finiteCoordinate p i) (scale_pos hm d p hij)

/-- Pull a finite parent mark into the calibrated reference frame. -/
def coordinate (d : Domain (m + 1)) (p : Domain (n + 1))
    (i j a : Fin (n + 1)) : ℝ :=
  finiteCoordinate d 0 + (finiteCoordinate p a - finiteCoordinate p i) / scale d p i j

theorem coordinate_strictMono (hm : 1 ≤ m) (d : Domain (m + 1)) (p : Domain (n + 1))
    {i j : Fin (n + 1)} (hij : i < j) : StrictMono (coordinate d p i j) := by
  intro a b hab
  unfold coordinate
  apply add_lt_add_right
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right ((MarkedAffineSplice.coordinate_strictMono p) hab) _)
    (scale_pos hm d p hij)

theorem affine_coordinate (hm : 1 ≤ m) (d : Domain (m + 1)) (p : Domain (n + 1))
    (i j : Fin (n + 1)) (hij : i < j) (a : Fin (n + 1)) :
    (affine hm d p i j hij).apply (coordinate d p i j a) = finiteCoordinate p a := by
  have hs := (scale_pos hm d p hij).ne'
  change (BoundaryAffine.between (scale d p i j) (finiteCoordinate d 0)
    (finiteCoordinate p i) _).apply
      (finiteCoordinate d 0 + (finiteCoordinate p a - finiteCoordinate p i) / scale d p i j) = _
  rw [BoundaryAffine.between_apply]
  field_simp [hs]
  ring

@[simp] theorem coordinate_first (d : Domain (m + 1)) (p : Domain (n + 1))
    (i j : Fin (n + 1)) : coordinate d p i j i = finiteCoordinate d 0 := by
  simp [coordinate]

@[simp] theorem coordinate_last (hm : 1 ≤ m) (d : Domain (m + 1)) (p : Domain (n + 1))
    (i j : Fin (n + 1)) (hij : i < j) :
    coordinate d p i j j = finiteCoordinate d (Fin.last m) := by
  have hw := (width_pos hm d).ne'
  have hd := (sub_pos.mpr ((MarkedAffineSplice.coordinate_strictMono p) hij)).ne'
  unfold coordinate scale width
  field_simp [hw, hd]
  ring

/-- The actual disc automorphism from the calibrated reference component
into this parent. -/
def gauge (hm : 1 ≤ m) (d : Domain (m + 1)) (p : Domain (n + 1))
    (i j : Fin (n + 1)) (hij : i < j) : DiscAutomorphism :=
  ((outputFrame d).trans (affine hm d p i j hij).gauge).trans (outputFrame p).symm

theorem gauge_output (hm : 1 ≤ m) (d : Domain (m + 1)) (p : Domain (n + 1))
    (i j : Fin (n + 1)) (hij : i < j) :
    (gauge hm d p i j hij).toFun (d.puncture 0) = p.puncture 0 := by
  change (outputFrame p).invFun ((affine hm d p i j hij).gauge.toFun
    ((outputFrame d).toFun (d.puncture 0))) = _
  rw [outputFrame_output, BoundaryAffine.gauge_one, ← outputFrame_output p]
  exact (outputFrame p).inverse.1 (sphere_subset_closedBall (p.puncture_mem_discBoundary 0))

theorem gauge_pulled (hm : 1 ≤ m) (d : Domain (m + 1)) (p : Domain (n + 1))
    (i j : Fin (n + 1)) (hij : i < j) (a : Fin (n + 1)) :
    (gauge hm d p i j hij).invFun (p.puncture a.succ) =
      (outputFrame d).invFun (realBoundaryPoint (coordinate d p i j a)) := by
  let x := coordinate d p i j a
  let z := (outputFrame d).invFun (realBoundaryPoint x)
  have hz : z ∈ closedDisc := (outputFrame d).mapsTo_closed_inv (DomainTree.realBoundaryPoint_mem_closed x)
  have hA : (gauge hm d p i j hij).toFun z = p.puncture a.succ := by
    change (outputFrame p).invFun ((affine hm d p i j hij).gauge.toFun
      ((outputFrame d).toFun ((outputFrame d).invFun (realBoundaryPoint x)))) = _
    rw [(outputFrame d).inverse.2 (DomainTree.realBoundaryPoint_mem_closed x), BoundaryAffine.gauge_real,
      affine_coordinate, DomainTree.outputFrame_inv_input]
  rw [← hA]
  exact (gauge hm d p i j hij).inverse.1 hz

theorem gauge_forward (hm : 1 ≤ m) (d : Domain (m + 1)) (p : Domain (n + 1))
    (i j : Fin (n + 1)) (hij : i < j) (x : ℝ) :
    (outputFrame p).toFun ((gauge hm d p i j hij).toFun
      ((outputFrame d).invFun (realBoundaryPoint x))) =
        realBoundaryPoint ((affine hm d p i j hij).apply x) := by
  change (outputFrame p).toFun ((outputFrame p).invFun
    ((affine hm d p i j hij).gauge.toFun ((outputFrame d).toFun
      ((outputFrame d).invFun (realBoundaryPoint x))))) = _
  rw [(outputFrame d).inverse.2 (DomainTree.realBoundaryPoint_mem_closed x), BoundaryAffine.gauge_real,
    (outputFrame p).inverse.2 (DomainTree.realBoundaryPoint_mem_closed _)]

private def sourceAnchor (i j : Fin (n + 1)) : Fin 3 → Fin (n + 2) := ![0, i.succ, j.succ]

private theorem gauge_inv_anchor (hm : 1 ≤ m) (d : Domain (m + 1)) (p : Domain (n + 1))
    (i j : Fin (n + 1)) (hij : i < j) (a : Fin 3) :
    (gauge hm d p i j hij).invFun (p.puncture (sourceAnchor i j a)) =
      d.puncture (frameIndex (show 2 ≤ m + 1 by omega) a) := by
  fin_cases a
  · change (gauge hm d p i j hij).invFun (p.puncture 0) = d.puncture 0
    rw [← gauge_output hm d p i j hij]
    exact (gauge hm d p i j hij).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary _))
  · change (gauge hm d p i j hij).invFun (p.puncture i.succ) = d.puncture ((0 : Fin (m+1)).succ)
    rw [gauge_pulled, coordinate_first, DomainTree.outputFrame_inv_input]
  · change (gauge hm d p i j hij).invFun (p.puncture j.succ) = d.puncture ((Fin.last m).succ)
    rw [gauge_pulled, coordinate_last hm d p i j hij, DomainTree.outputFrame_inv_input]

variable {O : Type} {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
  {ds : ℕ → Domain (n + 1)} {d : Domain (m + 1)} {φ : ℕ → DiscAutomorphism}
  {π : Fin (n + 2) → Fin (m + 2)}

private theorem cluster_anchor (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)
    {i j : Fin (n + 1)} (hi : π i.succ = (0 : Fin (m + 1)).succ)
    (hj : π j.succ = (Fin.last m).succ) (a : Fin 3) :
    π (sourceAnchor i j a) = frameIndex (show 2 ≤ m + 1 by omega) a := by
  fin_cases a
  · exact hφ.2.1
  · exact hi
  · exact hj

private theorem relative_jets (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)
    {i j : Fin (n + 1)} (hij : i < j) (hi : π i.succ = (0 : Fin (m + 1)).succ)
    (hj : π j.succ = (Fin.last m).succ) (reverse : Bool)
    {S K : Set ℂ} (hS : S ⊆ closedDisc) (hU : UniqueDiffOn ℝ S)
    (hK : IsCompact K) (hKS : K ⊆ S) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r
        (if reverse then (gauge hm d (ds k) i j hij).invFun ∘ (φ k).toFun
          else (φ k).invFun ∘ (gauge hm d (ds k) i j hij).toFun) S)
      (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) S) atTop K := by
  let a (k : ℕ) := gauge hm d (ds k) i j hij
  let g (k : ℕ) := if reverse then (φ k).trans (a k).symm else (a k).trans (φ k).symm
  let p (t : Fin 3) := d.puncture (frameIndex (show 2 ≤ m + 1 by omega) t)
  let w (k : ℕ) (t : Fin 3) := (ds k).puncture (sourceAnchor i j t)
  let x (k : ℕ) (t : Fin 3) := if reverse then (φ k).invFun (w k t) else p t
  let y (k : ℕ) (t : Fin 3) := if reverse then p t else (φ k).invFun (w k t)
  have hpc (k : ℕ) (t : Fin 3) : w k t ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary _)
  have hp' (t : Fin 3) : p t ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary _)
  have hlim (t : Fin 3) : Tendsto (fun k ↦ (φ k).invFun (w k t)) atTop (𝓝 (p t)) := by
    have H := hφ.2.2.1 (sourceAnchor i j t)
    rwa [cluster_anchor hm hφ hi hj] at H
  have hInv (k : ℕ) (t : Fin 3) : (a k).invFun (w k t) = p t :=
    gauge_inv_anchor hm d (ds k) i j hij t
  have hfor (k : ℕ) (t : Fin 3) : (a k).toFun (p t) = w k t := by
    rw [← hInv k t, (a k).inverse.2 (hpc k t)]
  have hmatch (k : ℕ) (t : Fin 3) : (g k).toFun (x k t) = y k t := by
    cases reverse
    · change (φ k).invFun ((a k).toFun (p t)) = (φ k).invFun (w k t)
      rw [hfor]
    · change (a k).invFun ((φ k).toFun ((φ k).invFun (w k t))) = p t
      rw [(φ k).inverse.2 (hpc k t), hInv]
  have hx (t : Fin 3) : Tendsto (fun k ↦ x k t) atTop (𝓝 (p t)) := by
    cases reverse
    · exact tendsto_const_nhds
    · exact hlim t
  have hy (t : Fin 3) : Tendsto (fun k ↦ y k t) atTop (𝓝 (p t)) := by
    cases reverse
    · exact hlim t
    · exact tendsto_const_nhds
  have hc (k : ℕ) (t : Fin 3) : x k t ∈ closedDisc := by
    cases reverse
    · exact hp' t
    · exact (φ k).mapsTo_closed_inv (hpc k t)
  have hp : Injective p := (V4.polygonDomain_puncture_injective d).comp
    (frameIndex_strictMono (show 2 ≤ m + 1 by omega)).injective
  have H := V4.discAutomorphism_tendsto_jets_of_three_matches g x y p hp hx hy hc hmatch
    hS hU hK hKS r
  cases reverse <;> exact H

/-- The calibrated gauge and the supplied witness have the same compact
within-derivative limits in the reference component. -/
theorem relative_tendsto_jets (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)
    {i j : Fin (n + 1)} (hij : i < j) (hi : π i.succ = (0 : Fin (m + 1)).succ)
    (hj : π j.succ = (Fin.last m).succ) (K : Set ℂ) (hK : IsCompact K)
    (hKS : K ⊆ d.surface) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r ((φ k).invFun ∘ (gauge hm d (ds k) i j hij).toFun) d.surface)
      (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) d.surface) atTop K :=
  relative_jets hm hφ hij hi hj false (S := d.surface) (fun _ hz ↦ hz.1) d.uniqueDiffOn_surface hK hKS r

private theorem relative_reverse_uniform (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)
    {i j : Fin (n + 1)} (hij : i < j) (hi : π i.succ = (0 : Fin (m + 1)).succ)
    (hj : π j.succ = (Fin.last m).succ) :
    TendstoUniformlyOn (fun k ↦ (gauge hm d (ds k) i j hij).invFun ∘ (φ k).toFun)
      id atTop closedDisc := by
  have H := relative_jets hm hφ hij hi hj true (S := closedDisc) (K := closedDisc)
    Subset.rfl (V4.uniqueDiffOn_closedBall_of_pos (0 : ℂ) one_pos)
    (isCompact_closedBall 0 1) Subset.rfl 0
  simpa only [Bool.true_eq, ite_true, Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using H

/-- Every calibrated parent puncture has its stated limit, including the
finite parent marks in the output cluster. -/
theorem gauge_puncture_tendsto (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)
    {i j : Fin (n + 1)} (hij : i < j) (hi : π i.succ = (0 : Fin (m + 1)).succ)
    (hj : π j.succ = (Fin.last m).succ) (b : Fin (n + 2)) :
    Tendsto (fun k ↦ (gauge hm d (ds k) i j hij).invFun ((ds k).puncture b))
      atTop (𝓝 (d.puncture (π b))) := by
  let a (k : ℕ) := gauge hm d (ds k) i j hij
  let w (k : ℕ) := (φ k).invFun ((ds k).puncture b)
  let z (k : ℕ) := (a k).invFun ((ds k).puncture b)
  have hc (k : ℕ) : (ds k).puncture b ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary b)
  have hw (k : ℕ) : w k ∈ closedDisc := (φ k).mapsTo_closed_inv (hc k)
  have he (k : ℕ) : ((a k).invFun ∘ (φ k).toFun) (w k) = z k := by
    exact congrArg (a k).invFun ((φ k).inverse.2 (hc k))
  apply (hφ.2.2.1 b).congr_dist
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (relative_reverse_uniform hm hφ hij hi hj) ε hε]
    with k hk
  have H := hk (w k) (hw k)
  rw [he] at H
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
  simpa only [id_eq, w, z, dist_comm] using H

theorem realBoundaryPoint_tendsto_cluster (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π) {i j : Fin (n + 1)} (hij : i < j)
    (hi : π i.succ = (0 : Fin (m + 1)).succ) (hj : π j.succ = (Fin.last m).succ)
    (a : Fin (n + 1)) :
    Tendsto (fun k ↦ realBoundaryPoint (coordinate d (ds k) i j a))
      atTop (𝓝 ((outputFrame d).toFun (d.puncture (π a.succ)))) := by
  have H := (DomainTree.outputFrame_toFun_continuous d).continuousAt.tendsto.comp
    (gauge_puncture_tendsto hm hφ hij hi hj a.succ)
  refine H.congr fun k ↦ ?_
  simp only [Function.comp_apply, gauge_pulled,
    (outputFrame d).inverse.2 (DomainTree.realBoundaryPoint_mem_closed _)]

theorem coordinate_tendsto_of_finite_cluster (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π) {i j : Fin (n + 1)} (hij : i < j)
    (hi : π i.succ = (0 : Fin (m + 1)).succ) (hj : π j.succ = (Fin.last m).succ)
    (a : Fin (n + 1)) (b : Fin (m + 1)) (hab : π a.succ = b.succ) :
    Tendsto (fun k ↦ coordinate d (ds k) i j a) atTop (𝓝 (finiteCoordinate d b)) := by
  have H := realBoundaryPoint_tendsto_cluster hm hφ hij hi hj a
  rw [hab, outputFrame_input] at H
  exact tendsto_real_of_tendsto_realBoundaryPoint H

theorem coordinate_escapes_of_output_cluster (hm : 1 ≤ m)
    (hφ : V4.ComponentLimit X Y ds d φ π) {i j : Fin (n + 1)} (hij : i < j)
    (hi : π i.succ = (0 : Fin (m + 1)).succ) (hj : π j.succ = (Fin.last m).succ)
    (a : Fin (n + 1)) (ha : π a.succ = 0) :
    (a < i → Tendsto (fun k ↦ coordinate d (ds k) i j a) atTop atBot) ∧
      (j < a → Tendsto (fun k ↦ coordinate d (ds k) i j a) atTop atTop) := by
  have H := realBoundaryPoint_tendsto_cluster hm hφ hij hi hj a
  rw [ha, outputFrame_output] at H
  constructor
  · intro h
    apply tendsto_atBot.2
    intro b
    exact (RealBoundaryMarks.eventually_lt_of_escape_left H
      (tendsto_const_nhds (x := finiteCoordinate d 0)) (fun k ↦ by
        simpa only [coordinate_first] using coordinate_strictMono hm d (ds k) hij h) b).mono
      (fun _ hk ↦ hk.le)
  · intro h
    apply Filter.tendsto_atTop.2
    intro b
    exact (RealBoundaryMarks.eventually_lt_of_escape_right H
      (tendsto_const_nhds (x := finiteCoordinate d (Fin.last m))) (fun k ↦ by
        simpa only [coordinate_last hm d (ds k) i j hij] using coordinate_strictMono hm d (ds k) hij h)
      b).mono (fun _ hk ↦ hk.le)

end ComponentCalibration

end JainFirst.NativeInterface.V2

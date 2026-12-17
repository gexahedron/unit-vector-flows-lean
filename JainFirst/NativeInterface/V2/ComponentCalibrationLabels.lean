module

public import JainFirst.NativeInterface.V2.SingleComponentClusterLabels
import all JainFirst.NativeInterface.V2.SingleComponentClusterLabels
import all JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.TreeLimitMarkClusters
import all JainFirst.NativeInterface.V2.SingleComponentCalibration
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.GeometricCounts

/-! The actual affine calibration preserves the labelled stable component witness. -/

open Complex Filter Function Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.ComponentCalibration

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ}
  {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
  {ds : ℕ → Domain (n + 1)} {d : Domain (m + 1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}

/-- The three-anchor affine calibration is itself a labelled component limit with the original
cluster map. Every side lies in the actual gap between its adjacent clusters eventually. -/
theorem gauge_componentLimit (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)
    {a b : Fin (n + 1)} (hab : a < b)
    (ha : π a.succ = (0 : Fin (m + 1)).succ) (hb : π b.succ = (Fin.last m).succ) :
    V4.ComponentLimit X Y ds d (fun k ↦ gauge hm d (ds k) a b hab) π := by
  let left := firstFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
  let right := lastFiniteClusterIndex (componentLimit_surjective hφ) (componentLimit_output hφ)
  let j : Fin (m + 2) → Fin (n + 2) := Fin.cases (RealBoundaryMarks.sideAfter (right (Fin.last m)))
    (fun i ↦ (left i).succ)
  let ψ (k : ℕ) := gauge hm d (ds k) a b hab
  let F (k : ℕ) := affine hm d (ds k) a b hab
  let R := realBoundaryMarks d
  let P (k : ℕ) : RealBoundaryMarks n := ⟨coordinate d (ds k) a b,
    coordinate_strictMono hm d (ds k) hab⟩
  have hFin (i : Fin (n + 1)) :
      Tendsto (fun k ↦ (P k).domain.puncture i.succ) atTop (𝓝 (R.domain.puncture (π i.succ))) := by
    simp only [RealBoundaryMarks.puncture_succ]
    have h := realBoundaryPoint_tendsto_cluster hm hφ hab ha hb i
    have he (l : Fin (m + 2)) : (outputFrame d).toFun (d.puncture l) = R.domain.puncture l := by
      refine Fin.cases ?_ (fun t ↦ ?_) l
      · rw [outputFrame_output, R.puncture_zero]
      · rw [outputFrame_input, R.puncture_succ]
        rfl
    rwa [he] at h
  have hI (i : Fin (m + 2)) (x : ℝ) (hx : x ∈ R.interval i) :
      ∀ᶠ k in atTop, x ∈ (P k).interval (j i) := by
    cases i using Fin.cases with
    | zero =>
      exact RealBoundaryMarks.interval_after_last_cluster P R π hFin (right (Fin.last m))
        (cluster_lastFiniteClusterIndex _ _ _) (fun _ hi he ↦
          hi.not_ge (le_lastFiniteClusterIndex _ _ he)) hx
    | succ i =>
      exact RealBoundaryMarks.interval_preceding_first_cluster P R π hFin i (left i)
        (cluster_firstFiniteClusterIndex _ _ _) (fun _ hi he ↦
          hi.not_ge (firstFiniteClusterIndex_le _ _ he)) hx
  have hLabel (i : Fin (m + 2)) : FloerGeometry.sideLabels X (j i) = FloerGeometry.sideLabels Y i := by
    have h := componentLimit_clusterBoundaryLabels hm hφ
    cases i using Fin.cases with
    | zero =>
      rw [show j 0 = RealBoundaryMarks.sideAfter (right (Fin.last m)) from rfl,
        RealBoundaryMarks.sideLabels_sideAfter]
      exact h.2
    | succ i =>
      simpa only [j, Fin.cases_succ, FloerGeometry.sideLabels] using h.1 i
  refine ⟨hφ.1, hφ.2.1, gauge_puncture_tendsto hm hφ hab ha hb, ?_⟩
  intro i z hz
  have hFz := mem_image_of_mem (outputFrame d).toFun hz
  rw [outputFrame_side_eq_image] at hFz
  obtain ⟨x,hx,hxz⟩ := hFz
  filter_upwards [hI i x hx] with k hk
  have hK := ((P k).mem_interval_iff (m' := realBoundaryMarks (ds k)) (F k).strictMono_apply
    (fun i ↦ (affine_coordinate hm d (ds k) a b hab i).symm) (j i) x).2 hk
  have hR := mem_image_of_mem realBoundaryPoint hK
  rw [← outputFrame_side_eq_image] at hR
  obtain ⟨y,hy,he⟩ := hR
  have hzC := (d.side_subset_surface i hz).1
  have hG := gauge_forward hm d (ds k) a b hab x
  rw [hxz, (outputFrame d).inverse.1 hzC] at hG
  have hEq : y = (ψ k).toFun z := (outputFrame (ds k)).inverse.1.injOn
    ((ds k).side_subset_surface (j i) hy).1 ((ψ k).mapsTo_closed hzC) (he.trans hG.symm)
  exact ⟨j i, hEq ▸ hy, hLabel i⟩

end JainFirst.NativeInterface.V2.ComponentCalibration


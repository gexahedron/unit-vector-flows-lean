module

public import JainFirst.Floer.ProjectiveBlockHamiltonianModel
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterVanishing
public import JainFirst.NativeInterface.V2.SingleComponentCompactGeometry
import all JainFirst.Floer.ProjectiveBlockHamiltonianModel
import all JainFirst.Floer.V4.Coherence
import all JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel

/-! Uniform vanishing of unmatched calibrated masks on a compact marked component. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ}
  {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → PolygonDomain (n+1)} {d : PolygonDomain (m+1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
  (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "A" => Fin (n+1) → ℂ
local notation "u₀" => componentProjectiveMarks d π
local notation "W" => outputHalfPlaneCoordinate d
local notation "layout" => componentLimit_blockLayout hm hφ
local notation "expand" => ComponentBlockLayout.expandBlock layout

include hm hφ in
theorem calibratedProjectiveMarks_tendsto {a b : Fin (n+1)} (hab : a < b)
    (ha : π a.succ = (0 : Fin (m+1)).succ) (hb : π b.succ = (Fin.last m).succ) :
    Tendsto (fun k (i : Fin (n+1)) ↦ realBoundaryPoint (ComponentCalibration.coordinate d (ds k) a b i))
      atTop (𝓝 u₀) :=
  tendsto_pi_nhds.mpr fun i ↦ ComponentCalibration.realBoundaryPoint_tendsto_cluster hm hφ hab ha hb i

private theorem calibrated_unexpandedMask_eventually_eq_zero_of_ne {a b : Fin (n+1)} (hab : a < b)
    (ha : π a.succ = (0 : Fin (m+1)).succ) (hb : π b.succ = (Fin.last m).succ)
    {F : Set ℂ} (hF : IsCompact F) (hFs : F ⊆ d.surface) :
    ∀ᶠ k in atTop, ∀ z ∈ F, ∀ B : ConsecutiveMarkBlock (n+1), B ∉ range expand →
      W z ≠ (ComponentCalibration.coordinate d (ds k) a b B.first : ℂ) →
        blockMask (ComponentCalibration.coordinate d (ds k) a b) B (W z) = 0 := by
  let y (k : ℕ) := ComponentCalibration.coordinate d (ds k) a b
  let u (k : ℕ) (i : Fin (n+1)) := realBoundaryPoint (y k i)
  have hu := calibratedProjectiveMarks_tendsto hm hφ hab ha hb
  have hBlock (B : ConsecutiveMarkBlock (n+1)) : ∀ᶠ k in atTop, ∀ z ∈ F,
      B ∉ range expand → W z ≠ (y k B.first : ℂ) → blockMask (y k) B (W z) = 0 := by
    by_cases hB : B ∈ range expand
    · exact Eventually.of_forall fun _ _ _ hB' _ ↦ (hB' hB).elim
    let R : Set (A × ℂ) := {p | ∀ y : Fin (n+1) → ℝ, StrictMono y →
      (∀ j, p.1 j = realBoundaryPoint (y j)) → W p.2 ≠ (y B.first : ℂ) → blockMask y B (W p.2) = 0}
    obtain ⟨ε,hε,hBall⟩ := exists_closedBall_prod_property (a := u₀) (R := R) hF (by
      intro z hz
      have hW := outputHalfPlaneCoordinate_contDiffAt_fixed d (hFs hz)
      have hCW : ContinuousAt ((outputHalfPlaneCoordinate d) ∘ (Prod.snd : A × ℂ → ℂ)) (u₀,z) :=
        hW.continuousAt.comp continuousAt_snd
      have hC : ContinuousAt (fun p : A × ℂ ↦ (p.1,W p.2)) (u₀,z) :=
        continuousAt_fst.prodMk hCW
      exact hC.eventually (componentLimit_unexpandedMask_eventually_eq_zero hm hφ B hB (W z)
        (outputHalfPlaneCoordinate_ne_mark d (hFs hz))))
    filter_upwards [hu.eventually (ball_mem_nhds u₀ hε)] with k hk z hz _ hzNe
    exact hBall (show (u k,z) ∈ closedBall u₀ ε ×ˢ F from ⟨ball_subset_closedBall hk,hz⟩)
      (y k) (ComponentCalibration.coordinate_strictMono hm d (ds k) hab) (fun _ ↦ rfl) hzNe
  filter_upwards [eventually_all.2 hBlock] with k hk z hz B
  exact hk B z hz

/-- A point that remains on the actual parent surface avoids every
calibrated finite parent mark in its reference affine coordinate. -/
theorem calibrated_surface_coordinate_ne (d : PolygonDomain (m+1)) (p : PolygonDomain (n+1))
    {a b : Fin (n+1)} (hm : 1 ≤ m) (hab : a < b) {z : ℂ} (hz : z ∈ d.surface)
    (hp : (ComponentCalibration.gauge hm d p a b hab).toFun z ∈ p.surface) (i : Fin (n+1)) :
    outputHalfPlaneCoordinate d z ≠ (ComponentCalibration.coordinate d p a b i : ℂ) := by
  let f := ComponentCalibration.affine hm d p a b hab
  intro he
  apply outputHalfPlaneCoordinate_ne_mark p hp i
  rw [ComponentCalibration.gauge_outputHalfPlaneCoordinate hm d p a b hab hz,he]
  change (f.scale : ℂ) * (ComponentCalibration.coordinate d p a b i : ℂ) + (f.offset : ℂ) =
    (finiteCoordinate p i : ℂ)
  rw [← ofReal_mul,← ofReal_add]
  exact congrArg Complex.ofReal (ComponentCalibration.affine_coordinate hm d p a b hab i)

/-- An unexpanded block has exactly zero weight on every compact subset of
the component for all sufficiently advanced members of the actual sequence. -/
theorem calibrated_unexpandedMask_eventually_eq_zero {a b : Fin (n+1)} (hab : a < b)
    (ha : π a.succ = (0 : Fin (m+1)).succ) (hb : π b.succ = (Fin.last m).succ)
    {F : Set ℂ} (hF : IsCompact F) (hFs : F ⊆ d.surface) :
    ∀ᶠ k in atTop, ∀ z ∈ F, ∀ B : ConsecutiveMarkBlock (n+1), B ∉ range expand →
      blockMask (ComponentCalibration.coordinate d (ds k) a b) B (W z) = 0 := by
  let g (k : ℕ) := ComponentCalibration.gauge hm d (ds k) a b hab
  have hG := ComponentCalibration.gauge_puncture_tendsto hm hφ hab ha hb
  have hMap := eventually_mapsTo_parentSurface_of_pulledPunctures ds d g π hG hF hFs
  have hVanish := calibrated_unexpandedMask_eventually_eq_zero_of_ne hm hφ hab ha hb hF hFs
  filter_upwards [hMap,hVanish] with k hk hv z hz B hB
  exact hv z hz B hB (calibrated_surface_coordinate_ne d (ds k) hm hab (hFs hz) (hk hz) B.first)

end JainFirst.NativeInterface.V2

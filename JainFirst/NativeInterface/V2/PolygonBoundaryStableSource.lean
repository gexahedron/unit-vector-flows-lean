module

public import JainFirst.NativeInterface.V2.PolygonBoundaryWeakSource
public import JainFirst.NativeInterface.V2.AffineCylindricalSourceFrame
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates

/-! The closed half-plane coordinate for a stable polygon and the return
of a smooth local representative to the original punctured disc. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

variable {n : ℕ} (d : Domain n)

theorem exists_polygonBoundary_sourceHalfPlane_of_positive (hn : 1 ≤ n)
    {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d.side i) :
    ∃ (r : ℝ) (Ω : Opens ℂ), (r : ℂ) ∈ Ω ∧ fromOutputHalfPlane d r = w ∧
      (∀ z ∈ (Ω : Set ℂ), z + Complex.I ≠ 0) ∧
      MapsTo (fromOutputHalfPlane d) ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) d.surface ∧
      (∀ s : ℝ, (s : ℂ) ∈ Ω → fromOutputHalfPlane d s ∈ d.side i) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact exists_polygonBoundary_sourceHalfPlane d hw

theorem weakCauchyRiemannOn_comp_polygonBoundary_of_positive
    (hn : 1 ≤ n) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p : ℝ≥0∞} {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}
    (hu : IsWeakCauchyRiemannOn p d.surface J η u)
    (hJ : ∀ w ∈ d.surface, J w (u w) * J w (u w) = -1)
    {N : Set ℂ} (hN : IsOpen N) (hPole : ∀ z ∈ N, z + Complex.I ≠ 0)
    {r : ℝ} {ρ : ℝ} (hρ : closedBall (r : ℂ) ρ ⊆ N)
    (hMaps : MapsTo (fromOutputHalfPlane d)
      (ball (r : ℂ) ρ ∩ {z : ℂ | 0 ≤ z.im}) d.surface) :
    IsWeakCauchyRiemannOn p (ball (r : ℂ) ρ ∩ {z : ℂ | 0 ≤ z.im})
      (fun z v ↦ J (fromOutputHalfPlane d z) v)
      (fun z v ↦ crDirectionChange (J (fromOutputHalfPlane d z) v).toLinearMap
        (deriv (fromOutputHalfPlane d) z) (η (fromOutputHalfPlane d z) v))
      (u ∘ fromOutputHalfPlane d) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact weakCauchyRiemannOn_comp_polygonBoundary d hu hJ hN hPole hρ hMaps

theorem contDiffAt_fromOutputHalfPlane_of_positive (hn : 1 ≤ n)
    {z : ℂ} (hz : z + Complex.I ≠ 0) : ContDiffAt ℝ ∞ (fromOutputHalfPlane d) z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact contDiffAt_fromOutputHalfPlane_of_ne d hz

theorem contDiffOn_deriv_fromOutputHalfPlane_of_positive (hn : 1 ≤ n) {N : Set ℂ}
    (hN : ∀ z ∈ N, z + Complex.I ≠ 0) :
    ContDiffOn ℝ ∞ (deriv (fromOutputHalfPlane d)) N := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact contDiffOn_deriv_fromOutputHalfPlane d hN

theorem contDiffWithinAt_of_fromOutputHalfPlane
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : ℂ → V}
    {w : ℂ} (hw : w ∈ d.surface) {r : ℝ} (he : fromOutputHalfPlane d r = w)
    {Ω : Opens ℂ} (hr : (r : ℂ) ∈ Ω)
    (hu : ContDiffOn ℝ ∞ (u ∘ fromOutputHalfPlane d) ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im})) :
    ContDiffWithinAt ℝ ∞ u d.surface w := by
  let ψ := outputHalfPlaneCoordinate d
  let U : Set ℂ := (Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}
  have hrU : (r : ℂ) ∈ U := ⟨hr,by simp⟩
  have hEq : ψ w = (r : ℂ) := by
    rw [← he]
    exact fromOutputHalfPlane_right d (by simp)
  have hψ := outputHalfPlaneCoordinate_contDiffAt d hw
  have hN : ψ ⁻¹' U ∈ 𝓝[d.surface] w := by
    have hwΩ : ψ w ∈ Ω := by rwa [hEq]
    have ha : ψ ⁻¹' (Ω : Set ℂ) ∈ 𝓝 w :=
      hψ.continuousAt.preimage_mem_nhds (Ω.isOpen.mem_nhds hwΩ)
    have hb : ψ ⁻¹' {z : ℂ | 0 ≤ z.im} ∈ 𝓝[d.surface] w :=
      mem_of_superset self_mem_nhdsWithin (fun z hz ↦
        (show 0 ≤ (ψ z).im ∧ _ from outputHalfPlane_mapsTo d hz).1)
    exact inter_mem (mem_nhdsWithin_of_mem_nhds ha) hb
  have h := (hu r hrU).comp_of_preimage_mem_nhdsWithin_of_eq w hψ.contDiffWithinAt hN hEq
  exact h.congr_of_mem (fun z hz ↦ congrArg u (fromOutputHalfPlane_left d hz).symm) hw

end JainFirst.NativeInterface.V2.MarkedAffineSplice

module

public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube

/-! Both physical nonlinear brane traces are maintained by the exact
transport of the two old trace planes into the stationary chart. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "time" b => (ite (b = true) (1 : ℝ) 0)

variable (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (L : Bool → Set M)

private theorem undo_chord_time_boundary {R : Bool → ℝ → Submodule ℝ E}
    (D : SpatialStripTube I (M := M) δ R)
    (side : Bool) (s : ℝ) (x : E) (h : D.tube ((s,time side),x) ∈ L side) :
    (D.undoHamiltonian A hσ).tube ((s,time side),x) ∈ chordFlow A 0 (time side) ⁻¹' L side := by
  have hz : (s,time side) ∈ closedStrip := by cases side <;> norm_num [closedStrip]
  rw [D.undoHamiltonian_tube A hσ hz]
  change chordFlow A 0 (time side) (chordFlow A (time side) 0 (D.tube ((s,time side),x))) ∈ L side
  rwa [chordFlow_trans A hσ,chordFlow_self]

/-- For a true merged fibre displacement, the side condition is the
original physical brane, including at the two splice seams. -/
theorem chordFlowSplicedTube_mem_boundary
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) (ℓ : ℝ) (L : Bool → Set M)
    {r : ℝ}
    (hLMap : MapsTo eL (ball 0 r) (ball 0 S.radius))
    (hRMap : MapsTo eR (ball 0 r) (ball 0 T.radius))
    (hTraceS : ∀ side : Bool, ∀ s : ℝ, ∀ y ∈ (P side s : Set E), y ∈ ball 0 S.radius →
      S.tube ((s,time side),y) ∈ L side)
    (hTraceT : ∀ side : Bool, ∀ s : ℝ, ∀ y ∈ (Q side s : Set E), y ∈ ball 0 T.radius →
      T.tube ((s,time side),y) ∈ L side)
    (hFlat : ∀ side : Bool, ψ.toOpenPartialHomeomorph.IsImage
      (chordFlow A 0 (time side) ⁻¹' L side) (B side))
    (side : Bool) (s : ℝ) (x : E) (hx : x ∈ ball 0 r)
    (hPlane : x ∈ chordSplicedPlanes A hσ ψ S T eL eR B ℓ side s)
    (hMiddle : -1 < s → s < 1 →
      let z : Point := (s,time side)
      let Kz := chordFibreJacobian A hσ ψ S T ℓ z
      let Jz := chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ z
      let y₀ := Kz.1.inverse (Jz x)
      let y₁ := Kz.2.inverse (Jz x)
      Kz.1.IsInvertible ∧ Kz.2.IsInvertible ∧
      (∀ y, Kz.1 y ∈ B side ↔ y ∈ P side (s+ℓ)) ∧
      (∀ y, Kz.2 y ∈ B side ↔ y ∈ Q side (s-ℓ)) ∧
      y₀ ∈ ball 0 S.radius ∧ y₁ ∈ ball 0 T.radius ∧
      (S.undoHamiltonian A hσ).tube ((s+ℓ,time side),y₀) ∈ (ψ.source : Set M) ∧
      (T.undoHamiltonian A hσ).tube ((s-ℓ,time side),y₁) ∈ (ψ.source : Set M) ∧
      chordSplicedCoordinate A hσ ψ S T eL eR ℓ z x ∈ (ψ.target : Set E)) :
    chordFlowSplicedTube A hσ ψ S T eL eR ℓ ((s,time side),x) ∈ L side := by
  let K := chordFibreJacobian A hσ ψ S T ℓ
  let J := chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ
  by_cases hs : s ≤ -1
  · rw [chordFlowSplicedTube_left A hσ ψ S T eL eR ℓ _ hs,Prod.mk_add_mk,add_zero]
    rw [chordSplicedPlanes,ite_eq_left hs] at hPlane
    exact hTraceS side (s+ℓ) (eL x) hPlane (hLMap hx)
  · by_cases ht : 1 ≤ s
    · rw [chordFlowSplicedTube_right A hσ ψ S T eL eR ℓ _ ht,Prod.mk_sub_mk,sub_zero]
      rw [chordSplicedPlanes,ite_eq_right hs,ite_eq_left ht] at hPlane
      exact hTraceT side (s-ℓ) (eR x) hPlane (hRMap hx)
    · let z : Point := (s,time side)
      obtain ⟨h₀,h₁,hP,hQ,hB₀,hB₁,hS,hT,hN⟩ := hMiddle (lt_of_not_ge hs) (lt_of_not_ge ht)
      have hRead₀ : (K z).1.inverse (J z x) ∈ P side (s+ℓ) →
          (S.undoHamiltonian A hσ).coordinateTube ψ ((s+ℓ,time side),(K z).1.inverse (J z x)) ∈ B side :=
        fun hy ↦ ((hFlat side).apply_mem_iff hS).2
          (undo_chord_time_boundary A hσ L S side _ _ (hTraceS side _ _ hy hB₀))
      have hRead₁ : (K z).2.inverse (J z x) ∈ Q side (s-ℓ) →
          (T.undoHamiltonian A hσ).coordinateTube ψ ((s-ℓ,time side),(K z).2.inverse (J z x)) ∈ B side :=
        fun hy ↦ ((hFlat side).apply_mem_iff hT).2
          (undo_chord_time_boundary A hσ L T side _ _ (hTraceT side _ _ hy hB₁))
      have hChart := chordSplicedCoordinate_mem_common_trace A hσ ψ S T eL eR B ℓ side
        (lt_of_not_ge hs) (lt_of_not_ge ht) x hPlane h₀ h₁ hP hQ hRead₀ hRead₁
      have hBack := ((hFlat side).symm_apply_mem_iff hN).2 hChart
      change chordFlow A 0 (time side) (ψ.symm (chordSplicedCoordinate A hσ ψ S T eL eR ℓ z x)) ∈ L side at hBack
      simpa only [chordFlowSplicedTube,ite_eq_right hs,ite_eq_right ht,chordFlowChartTube] using hBack

end JainFirst.Floer.V4

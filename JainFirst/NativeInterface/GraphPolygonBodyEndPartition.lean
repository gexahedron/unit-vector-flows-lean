module

public import JainFirst.NativeInterface.GraphPolygonBodyCover
public import JainFirst.Floer.V4.PolygonCharts.AffineEndPartition

/-! The finite actual body frames and the original affine ends give one
scalar partition on the punctured polygon. No added punctures are used. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer Floer.V4 V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] {n : ℕ} {d : Domain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (labels : Fin (n+1) → Option Floer.V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)
  (hSide : ∀ i, MapsTo u (d.side i) (Floer.V2.decoratedLabels G (labels i)))

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))

/-- A partition on a compact set containing the actual body support
extends by the actual end cutoffs to an exact partition of the surface. -/
theorem bodyEnd_partition {hn : 1 ≤ n} (R : AffineEndRadii d hn)
    {cutoff : ℝ} {K : Set ℂ}
    (hSupport : ∀ z ∈ d.surface, R.bodyCutoff cutoff z ≠ 0 → z ∈ K)
    {ι : Type} [Fintype ι] (ρ : ι → ℂ → ℝ)
    (hSum : ∀ z ∈ K, ∑ i, ρ i z = 1) {z : ℂ} (hz : z ∈ d.surface) :
    (∑ i, R.endCutoff cutoff i z) + ∑ j, R.bodyCutoff cutoff z * ρ j z = 1 := by
  classical
  have hBody : (∑ j, R.bodyCutoff cutoff z * ρ j z) = R.bodyCutoff cutoff z := by
    rw [← Finset.mul_sum]
    by_cases h : R.bodyCutoff cutoff z = 0
    · simp only [h, zero_mul]
    · rw [hSum z (hSupport z hz h), mul_one]
  rw [hBody, AffineEndRadii.bodyCutoff]
  ring

/-- The cover retains actual frame windows, smooth subordinate weights,
insertion guards, compact body support, and the global end/body identity. -/
theorem exists_finite_graphBodyEndPartition (hn : 1 ≤ n) (R : AffineEndRadii d hn)
    {cutoff : ℝ} (hcutoff : 0 ≤ cutoff)
    (C : ℂ → AlmostComplexStructure Fibre)
    (hC : ContDiffOn ℝ ∞ (fun z ↦ (C z).toLinearMap.toContinuousLinearMap) d.surface)
    (hComp : ∀ z ∈ d.surface,
      (GraphPolygonReferenceField.modelSymplecticForm u).Compatible (C z)) :
    ∃ (K : Set ℂ) (F : Finset K) (U : K → Set ℂ) (ρ η : F → ℂ → ℝ),
      IsCompact K ∧ K ⊆ d.surface ∧
      (∀ z ∈ d.surface, R.bodyCutoff cutoff z ≠ 0 → z ∈ K) ∧
      (∀ i : F, IsOpen (U i) ∧ IsCompact (closure (U i)) ∧
        GraphBodyFrameWindow G φ labels A hSide C (U i)) ∧
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ range (ρ i) ⊆ Icc 0 1 ∧ tsupport (ρ i) ⊆ U i) ∧
      (∀ i, ContDiff ℝ ∞ (η i) ∧ range (η i) ⊆ Icc 0 1 ∧
        HasCompactSupport (η i) ∧ tsupport (η i) ⊆ U i) ∧
      (∀ z ∈ K, ∑ i, ρ i z = 1) ∧
      (∀ i z, z ∈ K ∩ tsupport (ρ i) → η i =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ∀ z ∈ d.surface,
        (∑ i, R.endCutoff cutoff i z) + ∑ j, R.bodyCutoff cutoff z * ρ j z = 1 := by
  obtain ⟨K,hK,hKd,hSupport⟩ := R.exists_compact_bodyCutoff hcutoff
  obtain ⟨F,U,ρ,η,hFrame,hρ,hη,hSum,hGuard⟩ :=
    exists_finite_graphBodyFrameCover G φ labels A hSide hn C hC hComp hK hKd
  exact ⟨K,F,U,ρ,η,hK,hKd,hSupport,hFrame,hρ,hη,hSum,hGuard,
    fun z hz ↦ bodyEnd_partition R hSupport ρ hSum hz⟩

end JainFirst.NativeInterface.PolygonBodyLocalization

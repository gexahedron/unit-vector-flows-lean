module

public import JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures
import all JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures
public import JainFirst.Floer.V4.PolygonCharts.AffineEndClipCompact
public import JainFirst.Analysis.BoundedOpenComposition
import all JainFirst.Floer.V4.PolygonCharts.AffineEndClipCompact

/-! A fixed bounded source feature and uniform derivative bounds of the actual coefficients. -/

open Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n-2) → ℝ)
local notation "R" => harmonicAffineEndRadii d₀.val hn

/-- Shape coordinate of the reference source for finite-feature composition.
The actual signed collar clip keeps the time at every end. -/
def harmonicBlockSourceFeature : d₀.val.surface →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z : d₀.val.surface ↦ (R).clippedSource 0 z.val)
    (continuousOn_iff_continuous_domRestrict.mp
      (fun _ hz ↦ ((R).clippedSource_contDiffAt 0 hz).continuousAt.continuousWithinAt)) 1
    (fun z ↦ mem_closedBall_zero_iff.mp (((R).clippedSource_mapsTo_surface le_rfl) z.property).1)

theorem harmonicBlockSourceFeature_apply (w : d₀.val.surface) :
    harmonicBlockSourceFeature hn d₀ w = (R).clippedSource 0 w.val := by
  rw [harmonicBlockSourceFeature,BoundedContinuousFunction.coe_ofNormedAddCommGroup]

theorem harmonicBlockSourceFeature_closed_range_subset :
    closure (range (harmonicBlockSourceFeature hn d₀)) ⊆ d₀.val.surface := by
  obtain ⟨K,hK,hS,hMap⟩ := (R).exists_compact_clippedSource (cutoff := 0) le_rfl
  apply (closure_minimal ?_ hK.isClosed).trans hS
  rintro _ ⟨z,rfl⟩
  exact hMap z.property

theorem harmonicBlockSourceFeature_range_guard {K : Set B} (hK : K ⊆ (A).transportParameters) :
    K ×ˢ closure (range (harmonicBlockSourceFeature hn d₀)) ⊆ harmonicBlockCoefficientGuard hn d₀ δ :=
  fun _ hq ↦ harmonicBlockCoefficientGuard_of_surface hn d₀ δ (hK hq.1)
    (harmonicBlockSourceFeature_closed_range_subset hn d₀ hq.2)

/-- These finite data supply the complex-partner coordinates and both
Hamiltonian coefficient families used by the original cylindrical equation. -/
def harmonicBlockSourceCoefficientFeatures (q : B × ℂ) :
    (ℝ × ℝ) × (ConsecutiveMarkBlock n → ℝ × ℝ) × (ConsecutiveMarkBlock n → ℝ × ℝ) :=
  (harmonicTransportedPartner hn d₀ δ q,
    harmonicBlockHamiltonianFeatures hn d₀ δ false q, harmonicBlockHamiltonianFeatures hn d₀ δ true q)

theorem harmonicBlockSourceCoefficientFeatures_contDiffOn :
    ContDiffOn ℝ ∞ (harmonicBlockSourceCoefficientFeatures hn d₀ δ) (harmonicBlockCoefficientGuard hn d₀ δ) := by
  intro q hq
  exact ((harmonicTransportedPartner_contDiffAt hn d₀ δ hq.1).prodMk
    ((harmonicBlockHamiltonianFeatures_contDiffAt hn d₀ δ false hq).prodMk
      (harmonicBlockHamiltonianFeatures_contDiffAt hn d₀ δ true hq))).contDiffWithinAt

/-- All finite derivative orders are uniformly bounded on the same physical
coefficient family over a compact parameter slice. -/
theorem harmonicBlockSourceCoefficientFeatures_uniformContDiffOn {K : Set B}
    (hK : IsCompact K) (hKU : K ⊆ (A).transportParameters) (k : ℕ) :
    UniformContDiffOn ℝ k (harmonicBlockSourceCoefficientFeatures hn d₀ δ)
      (K ×ˢ closure (range (harmonicBlockSourceFeature hn d₀))) := by
  have hR := (harmonicBlockSourceFeature hn d₀).isBounded_range.isCompact_closure
  exact ContDiffOn.uniformContDiffOn (isOpen_harmonicBlockCoefficientGuard hn d₀ δ)
    (harmonicBlockSourceFeature_range_guard hn d₀ δ hKU) (hK.prod hR)
    ((harmonicBlockSourceCoefficientFeatures_contDiffOn hn d₀ δ).of_le (by simp))

end JainFirst.NativeInterface.V2

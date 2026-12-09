module

public import JainFirst.NativeInterface.PolygonSmoothCore
import all JainFirst.NativeInterface.Sobolev

/-! Boundary conditions of the actual smooth generators persist for every
completed polygon value, pointwise on each labelled side. -/

public noncomputable section

open Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "W" => PolygonW1p S d F p
local notation "Raw" => Lp (V × V × V) p S.measure

/-- Actual labelled planes hold at every completed boundary point. -/
theorem polygonValueRepresentative_mem_plane
    (read : W →L[ℝ] (↥d.surface →ᵇ V))
    (hRead : ∀ (ξ : ℂ → V) (b : W), ContDiffOn ℝ ∞ ξ d.surface →
      (b.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ →
      ∀ w : d.surface, read b w = ξ w.val)
    (v : W) (i : Fin (n + 1)) {w : ℂ} (hw : w ∈ d.side i)
    (hws : w ∈ d.surface) : read v ⟨w, hws⟩ ∈ F i w := by
  let z : d.surface := ⟨w, hws⟩
  let ev := (BoundedContinuousFunction.evalCLM ℝ z).comp read
  let K := (F i w).comap ev.toLinearMap
  have hK : IsClosed (K : Set W) :=
    (F i w).isClosed_of_finiteDimensional.preimage ev.continuous
  let R := K.map (W).subtype
  have hi : Topology.IsClosedEmbedding (Subtype.val : W → Raw) :=
    .subtypeVal (Submodule.isClosed_topologicalClosure _)
  have hR : IsClosed (R : Set Raw) := by
    change IsClosed ((Subtype.val : W → Raw) '' (K : Set W))
    exact hi.isClosedMap _ hK
  have hs : Submodule.span ℝ (polygonCore S d F p) ≤ R := by
    apply Submodule.span_le.mpr
    rintro a ⟨ξ, hξ, hcompact, hplane, hreal⟩
    have ha : a ∈ W := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨ξ, hξ, hcompact, hplane, hreal⟩)
    refine ⟨⟨a, ha⟩, ?_, rfl⟩
    change read ⟨a, ha⟩ z ∈ F i w
    rw [hRead ξ ⟨a, ha⟩ hξ hreal z]
    exact hplane i w hw
  have hW : W ≤ R := Submodule.topologicalClosure_minimal _ hs hR
  obtain ⟨a, ha, hav⟩ := hW v.property
  have he : a = v := Subtype.ext hav
  subst a
  exact ha

end JainFirst.NativeInterface

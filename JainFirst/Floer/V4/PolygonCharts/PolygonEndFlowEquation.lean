module

public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
public import JainFirst.NativeInterface.PolygonEndResidual
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! The actual polygon equation in the original Hamiltonian end coordinates. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {L : O → Set M} (D : FloerGeometry (form := form) L) (hD : D.MatchesEnds)
  (hform : form.IsNondegenerate) {n : ℕ} (X : Fin (n + 1) → O) (d : PolygonDomain n)
  {labels : Fin (n + 1) → Set M} {ends : Fin (n + 1) → C(ChordInterval, M)}
  (u : Polygon (D.polygonData n X d) labels ends) (i : Fin (n + 1))

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "B" => D.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (D.polygonData n X d) i)
local notation "v" => chordFlowRawEnd B (u.toFun ∘ e)

include hD

/-- Hamiltonian covariance of the genuine polygon equation at each point of
the actual end interior. -/
theorem polygonEndFlow_equation {z : ℝ × ℝ}
    (hz : z ∈ interior (endHalfStrip (decide (i = 0)))) :
    mfderiv P I v z (0, 1) =
      chordFlowPulledStructure B hform (v z) z.2 (mfderiv P I v z (1, 0)) := by
  have hs : ContMDiffOn P I ∞ (u.toFun ∘ e) (endHalfStrip (decide (i = 0))) :=
    u.smooth.comp ((D.polygonData n X d).endChart i).smooth.contMDiffOn
      ((D.polygonData n X d).endChart i).mapsTo_surface
  have hr : (D.polygonData n X d).residualAlong u.toFun (e z)
      (fderiv ℝ e z (1, 0)) = 0 := by
    rw [PolygonData.residualAlong_eq_crDirectionChange, PolygonData.residualAlong_one,
      u.equation _ (((D.polygonData n X d).endChart i).mapsTo_interior _ hz),
      sub_self, map_zero]
  rw [D.residualAlong_endChart_eq hD X d u.toFun u.smooth i hz, sub_eq_zero] at hr
  let A := chordFlowTangentTransport B hform (v z) z.2
  obtain ⟨h₁, h₂⟩ := chordFlowRawEnd_derivatives B hform
    (hs.contMDiffAt (mem_interior_iff_mem_nhds.mp hz))
  apply A.injective
  change (A (mfderiv P I v z (0, 1)) : E) =
    A (A.symm ((D.stripDataAtEnd X i).complexStructure.tangentEndomorphism
      (z.2, chordFlow B 0 z.2 (v z))
      (A (mfderiv P I v z (1, 0)))))
  rw [A.apply_symm_apply, h₁, h₂]
  have hJ := congrArg (fun x ↦ ((D.stripDataAtEnd X i).complexStructure.tangentEndomorphism (z.2, x)
    (mfderiv P I (u.toFun ∘ e) z (1, 0)) : E))
      (chordFlowRawEnd_recover B hform (u.toFun ∘ e) z)
  rw [hJ]
  exact hr

end JainFirst.Floer.V4

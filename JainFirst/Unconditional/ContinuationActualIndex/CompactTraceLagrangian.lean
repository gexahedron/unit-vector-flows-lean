module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameArea

/-! True Lagrangian traces in the original product frame at an arbitrary point of either edge. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)

theorem trace_lagrangian
    {B H N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
    {J : ModelWithCorners ℝ B H} [TopologicalSpace N] [ChartedSpace H N]
    (u : C(Square, Target)) (T : StripProductTransport u)
    (j : SmoothEmbedding J Iₛ ∞ N Target)
    (hj : (hωD).isNondegenerate.IsLagrangianEmbedding J j) (q : Square) (x : N) (hx : j x = u q) :
    (modelSymplecticForm u).IsLagrangian
      ((mfderiv J Iₛ j x).range.comap (T.tangentFromModel q).toContinuousLinearMap.toLinearMap) := by
  let L := (mfderiv J Iₛ j x).range
  let A : Fibre ≃L[ℝ] Fibre := T.tangentFromModel q
  have H : ((hωD).isNondegenerate.symplecticFormAt (u q)).IsLagrangian L := by
    rw [← hx]
    exact SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1 hj.isLagrangianMap x
  have hh := H.map_transport (e := (T.tangentFromModel q).symm.toLinearEquiv)
  rw [form_transport u T q] at hh
  have hE : L.map A.symm.toLinearEquiv.toLinearMap = L.comap A.toContinuousLinearMap.toLinearMap := by
    ext v
    change (∃ w ∈ L, A.symm w = v) ↔ A v ∈ L
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    · exact fun h ↦ ⟨A v,h,A.symm_apply_apply v⟩
  change (modelSymplecticForm u).IsLagrangian (L.comap A.toContinuousLinearMap.toLinearMap)
  rw [← hE]
  exact hh

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

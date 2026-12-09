module

public import JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians

/-!
# Intrinsic dimensions of the original graph-disc branes

These are the model spaces of the retained native brane presentations.
They identify the concrete product index calculations with the intrinsic
dimension appearing in the original disc endpoint contract.
-/

public noncomputable section

open Function Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped BigOperators Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The literal vertex brane has one three-dimensional trine per vertex. -/
theorem graphDiscVertexBrane_dimension :
    Module.finrank ℝ (graphBranes G φ Floer.V2.Label.vertex).modelSpace =
      3 * Fintype.card V := by
  change Module.finrank ℝ (V → Fin 3 → ℝ) = _
  simp [Module.finrank_pi_fintype, mul_comm]

/-- Cubic incidence identifies that intrinsic dimension with the number
of actual sphere factors in the original dart manifold. -/
theorem graphDiscVertexBrane_dimension_darts :
    Module.finrank ℝ (graphBranes G φ Floer.V2.Label.vertex).modelSpace =
      Fintype.card (Dart E) := by
  rw [graphDiscVertexBrane_dimension]
  have h := Fintype.card_congr (vertexDartEquiv G φ)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using h

variable [DecidableEq E]

/-- Every original intermediate stage has the same intrinsic dimension,
including the empty stage and the fully replaced stage. -/
theorem graphDiscStageBrane_dimension (s : Finset E) :
    Module.finrank ℝ (nativeStageBrane s).modelSpace = 2 * Fintype.card E := by
  have h := nativeStage_half_dimension s
  change 2 * Module.finrank ℝ (nativeStageBrane s).modelSpace =
    Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) at h
  simp only [Module.finrank_pi_fintype, finrank_euclideanSpace_fin,
    Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ,
    Dart, Fintype.card_prod, Fintype.card_bool] at h
  omega

/-- The stage's original brane dimension is exactly half the real
dimension of its literal ambient product. -/
theorem graphDiscStageBrane_dimension_darts (s : Finset E) :
    Module.finrank ℝ (nativeStageBrane s).modelSpace = Fintype.card (Dart E) := by
  rw [graphDiscStageBrane_dimension]
  simp [Dart, mul_comm]

end JainFirst.NativeInterface.V2

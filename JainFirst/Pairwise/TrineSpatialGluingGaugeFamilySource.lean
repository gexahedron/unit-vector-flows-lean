module

public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyFormula
public import JainFirst.Pairwise.TrineSpatialGluingProjectionGaugePlanes
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Chosen gauges on the original weighted completions

The choice made below concerns only a numerical bound. The forward field and
its inverse retain fixed formulas, independent of all choices of bounds.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

open JainFirst.Native.StripAnalysis JainFirst.NativeInterface.V2
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "Pt" => ℝ × ℝ
local notation "Endo" => V →L[ℝ] V
local notation "Planes" => Bool → ℝ → Submodule ℝ V
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Pt)

/-- A smooth bounded field respecting the literal boundary planes. -/
@[expose] def chosenBoundedFibreMap (P Q : Planes) (A : Pt → Endo)
    (hA : ContDiff ℝ ∞ A) (M : ℝ)
    (hM : ∀ z ∈ JainFirst.Floer.closedStrip, ‖A z‖ + ‖fderiv ℝ A z‖ ≤ M)
    (hMap : ∀ s, MapsTo (A (s, 0)) (P false s) (Q false s) ∧
      MapsTo (A (s, 1)) (P true s) (Q true s)) : StripFibreMap P Q where
  toFun := A
  smooth := hA.contDiffOn
  jetBound := memLp_top_stripFibreJetField_of_bound A
    (hA.of_le (by simp)).contDiffOn M (fun z hz ↦ hM z ⟨hz.1.le,hz.2.le⟩)
  valueBound := memLp_top_of_bound hA.continuous.aestronglyMeasurable M <| by
    filter_upwards [stripOpen_ae] with z hz
    exact (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ A z))).trans
      (hM z ⟨hz.1.le,hz.2.le⟩)
  mapsPlanes := hMap

/-- The selected gauge is given by the fixed transverse interpolation. -/
@[expose] def edgeWeightedSourceGauge
    (P Q : Planes) (C : Bool → ℝ → Endo)
    (hC : ∀ b, ContDiff ℝ ∞ (C b))
    (hSmall : ∀ b s, ‖C b s‖ ≤ 1 / 2)
    {K : ℝ} (hK : 0 ≤ K) (hD : ∀ b s, ‖deriv (C b) s‖ ≤ K)
    (hPlanes : ∀ b s v, (1 + C b s) v ∈ Q b s ↔ v ∈ P b s) :
    WeightedSourceGauge P Q := by
  let N := (edgeGauge_bounds C hC hSmall hK hD).choose
  have hb := (edgeGauge_bounds C hC hSmall hK hD).choose_spec
  have hA := hb.2.1
  have hInv := hb.2.2.1
  have hB := hb.2.2.2.1
  have hEdge := hb.2.2.2.2.1
  have hBound := hb.2.2.2.2.2.2
  have hMap (b : Bool) (s : ℝ) :
      MapsTo (edgeGauge C (s, if b then 1 else 0)) (P b s) (Q b s) := by
    intro v hv
    rw [hEdge]
    exact (hPlanes b s v).2 hv
  have hMapInv (b : Bool) (s : ℝ) :
      MapsTo (edgeGauge C (s, if b then 1 else 0)).inverse (Q b s) (P b s) := by
    intro v hv
    apply (hPlanes b s _).1
    rw [← hEdge, (hInv _).self_apply_inverse]
    exact hv
  exact {
    forward := chosenBoundedFibreMap P Q (edgeGauge C) hA N (fun z hz ↦ (hBound z hz).1)
      (fun s ↦ ⟨hMap false s, hMap true s⟩)
    inverse := chosenBoundedFibreMap Q P (fun z ↦ (edgeGauge C z).inverse) hB N
      (fun z hz ↦ (hBound z hz).2) (fun s ↦ ⟨hMapInv false s, hMapInv true s⟩)
    inverse_forward := fun z v ↦ (hInv z).inverse_apply_self v
    forward_inverse := fun z v ↦ (hInv z).self_apply_inverse v }

/-- The forward field is independent of every bound and proof argument. -/
theorem edgeWeightedSourceGauge_forward
    (P Q : Planes) (C : Bool → ℝ → Endo)
    (hC : ∀ b, ContDiff ℝ ∞ (C b))
    (hSmall : ∀ b s, ‖C b s‖ ≤ 1 / 2)
    {K : ℝ} (hK : 0 ≤ K) (hD : ∀ b s, ‖deriv (C b) s‖ ≤ K)
    (hPlanes : ∀ b s v, (1 + C b s) v ∈ Q b s ↔ v ∈ P b s) :
    (edgeWeightedSourceGauge P Q C hC hSmall hK hD hPlanes).forward.toFun = edgeGauge C := rfl

/-- The reverse field is the literal pointwise inverse of the forward field. -/
theorem edgeWeightedSourceGauge_inverse
    (P Q : Planes) (C : Bool → ℝ → Endo)
    (hC : ∀ b, ContDiff ℝ ∞ (C b))
    (hSmall : ∀ b s, ‖C b s‖ ≤ 1 / 2)
    {K : ℝ} (hK : 0 ≤ K) (hD : ∀ b s, ‖deriv (C b) s‖ ≤ K)
    (hPlanes : ∀ b s v, (1 + C b s) v ∈ Q b s ↔ v ∈ P b s) :
    (edgeWeightedSourceGauge P Q C hC hSmall hK hD hPlanes).inverse.toFun =
      fun z ↦ (edgeGauge C z).inverse := rfl

omit [CompleteSpace V] in
/-- Identical edge projectors give the identity throughout the strip. -/
theorem edgeGauge_projectionCorrection_self (p : Bool → ℝ → Endo) :
    edgeGauge (fun b s ↦ projectionCorrection (p b s) (p b s)) = fun _ ↦ 1 := by
  funext z
  simp [edgeGauge, projectionCorrection]

end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

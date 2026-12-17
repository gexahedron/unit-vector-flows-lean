module

public import JainFirst.Pairwise.TrineSpatialGluingProjectionGauge
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2FibreFieldTransport

/-!
# Exact weighted source identifications from bounded edge gauges

The gauge and its inverse act on the literal completed first jets. The
construction retains the exponential weight and both original trace
conditions; its action on the derivative slots is the product rule.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

open JainFirst.Native.StripAnalysis JainFirst.NativeInterface.V2
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "Pt" => ℝ × ℝ
local notation "Endo" => V →L[ℝ] V
local notation "Planes" => Bool → ℝ → Submodule ℝ V
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Pt)

/-- A bounded fibre isomorphism between the original moving-plane
domains, with its pointwise inverse retained as an actual fibre map. -/
structure WeightedSourceGauge (P Q : Planes) where
  forward : StripFibreMap P Q
  inverse : StripFibreMap Q P
  inverse_forward : ∀ z v, inverse.toFun z (forward.toFun z v) = v
  forward_inverse : ∀ z v, forward.toFun z (inverse.toFun z v) = v

/-- The two fibre maps induce a continuous linear equivalence of the
literal weighted completions at the unchanged weight. -/
@[expose] def WeightedSourceGauge.sourceEquiv {P Q : Planes}
    (A : WeightedSourceGauge P Q) (δ : ℝ) (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripW1p δ P p ≃L[ℝ] StripW1p δ Q p :=
  A.forward.sourceEquiv A.inverse (Eventually.of_forall A.inverse_forward)
    (Eventually.of_forall A.forward_inverse) δ hδ p

/-- The source equivalence has the exact product-rule action on all
three completed raw jet slots, not only on its value reader. -/
theorem WeightedSourceGauge.sourceEquiv_jet_ae {P Q : Planes}
    (A : WeightedSourceGauge P Q) (δ : ℝ) (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ P p) :
    (A.sourceEquiv δ hδ p x).val =ᵐ[ν] fun z ↦
      (A.forward.toFun z (x.val z).1,
        A.forward.toFun z (x.val z).2.1 +
          fderiv ℝ A.forward.toFun z (1, 0) (x.val z).1,
        A.forward.toFun z (x.val z).2.2 +
          fderiv ℝ A.forward.toFun z (0, 1) (x.val z).1) := by
  exact stripFibreFieldTransport_ae A.forward.toFun A.forward.smooth
    A.forward.jetBound δ P Q A.forward.mapsPlanes p x

private def boundedFibreMap (P Q : Planes) (A : Pt → Endo)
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

/-- Small bounded edge corrections which identify the two trace planes
produce an actual weighted source gauge. No decay, limiting-plane
identification or newly chosen weight is needed. -/
theorem exists_weightedSourceGauge
    (P Q : Planes) (C : Bool → ℝ → Endo)
    (hC : ∀ b, ContDiff ℝ ∞ (C b))
    (hSmall : ∀ b s, ‖C b s‖ ≤ 1 / 2)
    {K : ℝ} (hK : 0 ≤ K) (hD : ∀ b s, ‖deriv (C b) s‖ ≤ K)
    (hPlanes : ∀ b s v, (1 + C b s) v ∈ Q b s ↔ v ∈ P b s) :
    ∃ A : WeightedSourceGauge P Q,
      (∀ b s, A.forward.toFun (s, if b then 1 else 0) = 1 + C b s) ∧
      (∀ z, ‖A.forward.toFun z - 1‖ ≤ 1 / 2 ∧ ‖A.inverse.toFun z‖ ≤ 2) := by
  obtain ⟨A,N,_,hA,hInv,hB,hEdge,hNear,hBound⟩ :=
    exists_boundedEdgeGauge C hC hSmall hK hD
  have hMap (b : Bool) (s : ℝ) :
      MapsTo (A (s, if b then 1 else 0)) (P b s) (Q b s) := by
    intro v hv
    rw [hEdge]
    exact (hPlanes b s v).2 hv
  have hMapInv (b : Bool) (s : ℝ) :
      MapsTo (A (s, if b then 1 else 0)).inverse (Q b s) (P b s) := by
    intro v hv
    apply (hPlanes b s _).1
    rw [← hEdge, (hInv _).self_apply_inverse]
    exact hv
  let F := boundedFibreMap P Q A hA N (fun z hz ↦ (hBound z hz).1)
    (fun s ↦ ⟨hMap false s,hMap true s⟩)
  let B := boundedFibreMap Q P (fun z ↦ (A z).inverse) hB N
    (fun z hz ↦ (hBound z hz).2) (fun s ↦ ⟨hMapInv false s,hMapInv true s⟩)
  exact ⟨⟨F,B,fun z v ↦ (hInv z).inverse_apply_self v,
    fun z v ↦ (hInv z).self_apply_inverse v⟩,hEdge,hNear⟩

end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscTupleGeometry
public import JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! The exact Cartesian raw-state and residual transports use the true
linear regrouping on all slots of the completed round-disc domains. -/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 115000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "Eπ" => (Fin 3 → F)
local notation "E₃" => (F × (F × F))
local notation "R" => roundTorusMovingHemisphereDiscTupleLinear
private abbrev e : Eπ ≃L[ℝ] E₃ := (R).toContinuousLinearEquiv
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) P

/-- The target plane is the actual real-linear image of the source plane. -/
@[expose] def roundTorusMovingHemisphereDiscTuplePlanes (P : ℂ → Submodule ℝ Eπ) (z : ℂ) :
    Submodule ℝ E₃ := (P z).map (R).toLinearEquiv.toLinearMap

local notation "P₃" => roundTorusMovingHemisphereDiscTuplePlanes

@[simp] theorem roundTorusMovingHemisphereDiscTuplePlanes_mem (P : ℂ → Submodule ℝ Eπ)
    (z : ℂ) (v : Eπ) : R v ∈ P₃ P z ↔ v ∈ P z := by
  constructor
  · rintro ⟨w, hw, h⟩
    exact (R).injective h ▸ hw
  · intro h
    exact ⟨v, h, rfl⟩

/-- Genuine equivalence of the two completed Cartesian jet domains. -/
@[expose] def roundTorusMovingHemisphereDiscTupleDomain (P : ℂ → Submodule ℝ Eπ) : W(P) ≃L[ℝ] W(P₃ P) :=
  realCompactDiscJetEquiv (R).toContinuousLinearEquiv fun z _ v ↦ roundTorusMovingHemisphereDiscTuplePlanes_mem P z v

local notation "S" => roundTorusMovingHemisphereDiscTupleDomain (q := q)

/-- All three raw slots are moved, including the two a.e. derivative slots. -/
theorem roundTorusMovingHemisphereDiscTuple_represented (P : ℂ → Submodule ℝ Eπ) (x : W(P))
    {ξ : ℂ → Eπ} (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (h : (x.val : ℂ → Eπ × Eπ × Eπ) =ᵐ[μ] jet ξ) :
    ((S P x).val : ℂ → E₃ × E₃ × E₃) =ᵐ[μ] jet ((R : Eπ → E₃) ∘ ξ) := by
  rw [show (S P x).val = compactDiscRawSlotMapLp (e).toContinuousLinearMap x.val
    from realCompactDiscJetEquiv_val _ _ _]
  exact compactDiscRawSlotMapLp_represented (e).toContinuousLinearMap x.val hξ h

/-- The inverse raw representation also reads each literal slot. -/
theorem roundTorusMovingHemisphereDiscTuple_represented_symm (P : ℂ → Submodule ℝ Eπ) (x : W(P₃ P))
    {ξ : ℂ → E₃} (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (h : (x.val : ℂ → E₃ × E₃ × E₃) =ᵐ[μ] jet ξ) :
    (((S P).symm x).val : ℂ → Eπ × Eπ × Eπ) =ᵐ[μ] jet (((R).symm : E₃ → Eπ) ∘ ξ) := by
  rw [show ((S P).symm x).val = compactDiscRawSlotMapLp (e).symm.toContinuousLinearMap x.val from rfl]
  exact compactDiscRawSlotMapLp_represented (e).symm.toContinuousLinearMap x.val hξ h

/-- The raw coordinate law for a genuine linear equivalence holds even
for a field for which no separate smoothness lemma was assumed. This
keeps the orbit jets in the literal endpoint contract. -/
theorem roundTorusMovingHemisphereDiscTuple_representedAny (P : ℂ → Submodule ℝ Eπ)
    (x : W(P)) {ξ : ℂ → Eπ} (h : (x.val : ℂ → Eπ × Eπ × Eπ) =ᵐ[μ] jet ξ) :
    ((S P x).val : ℂ → E₃ × E₃ × E₃) =ᵐ[μ] jet ((R : Eπ → E₃) ∘ ξ) := by
  rw [show (S P x).val = compactDiscRawSlotMapLp (e).toContinuousLinearMap x.val
    from realCompactDiscJetEquiv_val _ _ _]
  have hz : ∀ᵐ z ∂μ, z ∈ openDisc := by
    unfold surfaceMeasure
    exact ae_restrict_mem Metric.isOpen_ball.measurableSet
  filter_upwards [compactDiscRawSlotMapLp_ae (e).toContinuousLinearMap x.val, h, hz] with z h₁ h₂ hzo
  have hd : fderivWithin ℝ ((R : Eπ → E₃) ∘ ξ) closedDisc z =
      (e).toContinuousLinearMap.comp (fderivWithin ℝ ξ closedDisc z) :=
    (e).comp_fderivWithin (f := ξ)
      (roundDiscClosed_uniqueDiffOn z (Metric.ball_subset_closedBall hzo))
  rw [h₁, h₂]
  simp only [surfaceJet, compactDiscNorm, one_smul, compactDiscRawSlotMap, hd]
  rfl

private theorem target_inverse {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X ≃L[ℝ] Y) (u : Lp X q μ) :
    L.symm.toContinuousLinearMap.compLpL q μ (L.toContinuousLinearMap.compLpL q μ u) = u := by
  apply Lp.ext
  filter_upwards [L.toContinuousLinearMap.coeFn_compLpL u,
    L.symm.toContinuousLinearMap.coeFn_compLpL (L.toContinuousLinearMap.compLpL q μ u)] with z hz hw
  rw [hw, hz]
  exact L.symm_apply_apply _

/-- The actual Lp residual target, read in the nested round tangent model. -/
def roundTorusMovingHemisphereDiscTupleTarget : Lp Eπ q μ ≃L[ℝ] Lp E₃ q μ :=
  ContinuousLinearEquiv.equivOfInverse ((e).toContinuousLinearMap.compLpL q μ)
    ((e).symm.toContinuousLinearMap.compLpL q μ) (target_inverse e) (target_inverse (e).symm)

/-- Target-coordinate conversion is the genuine pointwise composite a.e. -/
theorem roundTorusMovingHemisphereDiscTupleTarget_ae (y : Lp Eπ q μ) :
    roundTorusMovingHemisphereDiscTupleTarget y =ᵐ[μ] fun z ↦ R (y z) :=
  (e).toContinuousLinearMap.coeFn_compLpL y

end JainFirst.NativeInterface.V2

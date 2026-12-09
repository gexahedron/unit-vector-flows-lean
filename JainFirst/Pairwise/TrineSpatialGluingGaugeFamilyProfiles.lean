module

public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilySource
public import JainFirst.Pairwise.TrineSpatialGluingGaugeJetFields

/-!
# A chosen local family for continuously varying projector jets

The neighborhood is determined by the two actual projection corrections.
No bound uniform over the original parameter space is assumed: bounded
continuous first-derivative profiles give the required bound separately at
each parameter. The resulting fibre fields have one fixed formula.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endo" => V →L[ℝ] V
local notation "Planes" => Bool → ℝ → Submodule ℝ V

/-- The transition correction as a bounded longitudinal operator profile. -/
@[expose] def projectionCorrectionProfile (p q : ℝ →ᵇ Endo) : ℝ →ᵇ Endo :=
  (q-p) * (p+p-1)

/-- Its ordinary longitudinal derivative, expressed without differentiating
in the parameter. -/
@[expose] def projectionCorrectionDerivativeProfile
    (p q dp dq : ℝ →ᵇ Endo) : ℝ →ᵇ Endo :=
  (dq-dp) * (p+p-1) + (q-p) * (dp+dp)

/-- The bounded correction represents the projection transition. -/
theorem projectionCorrectionProfile_apply (p q : ℝ →ᵇ Endo) (s : ℝ) :
    projectionCorrectionProfile p q s = projectionCorrection (p s) (q s) := rfl

/-- The derivative profile is the actual derivative of the correction. -/
theorem projectionCorrectionDerivativeProfile_apply
    (p q dp dq : ℝ →ᵇ Endo) (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    (hdp : ∀ s, dp s = deriv p s) (hdq : ∀ s, dq s = deriv q s) (s : ℝ) :
    projectionCorrectionDerivativeProfile p q dp dq s =
      deriv (projectionCorrectionProfile p q) s := by
  have h := (((hq s).hasDerivAt.sub (hp s).hasDerivAt).mul
    (((hp s).hasDerivAt.add (hp s).hasDerivAt).sub (hasDerivAt_const s (1 : Endo))))
  change (dq s-dp s)*(p s+p s-1)+(q s-p s)*(dp s+dp s) = _
  rw [hdp, hdq]
  have he : (projectionCorrectionProfile p q : ℝ → Endo) =
      fun r ↦ (q r-p r)*(p r+p r-1) := by
    funext r
    rfl
  rw [he]
  simpa only [sub_zero, Pi.mul_def, Pi.sub_def, Pi.add_def] using h.deriv.symm

/-- The explicit neighborhood on which both transition corrections are small. -/
@[expose] def projectionGaugeNeighborhood {α : Type*}
    (p : α → Bool → ℝ →ᵇ Endo) (a₀ : α) : Set α :=
  {a | ‖projectionCorrectionProfile (p a₀ false) (p a false)‖ < 1/2 ∧
       ‖projectionCorrectionProfile (p a₀ true) (p a true)‖ < 1/2}

/-- The selected neighborhood is open in the original parameter topology. -/
theorem isOpen_projectionGaugeNeighborhood {α : Type*} [TopologicalSpace α]
    (p : α → Bool → ℝ →ᵇ Endo) (hp : ∀ b, Continuous (fun a ↦ p a b)) (a₀ : α) :
    IsOpen (projectionGaugeNeighborhood p a₀) := by
  have hc (b : Bool) : Continuous
      (fun a ↦ projectionCorrectionProfile (p a₀ b) (p a b)) :=
    ((hp b).sub continuous_const).mul continuous_const
  have hn (b : Bool) : Continuous
      (fun a ↦ ‖projectionCorrectionProfile (p a₀ b) (p a b)‖) := by
    change Continuous (fun a ↦ dist (projectionCorrectionProfile (p a₀ b) (p a b)) 0)
    exact (hc b).dist continuous_const
  exact (isOpen_lt (hn false) continuous_const).inter
    (isOpen_lt (hn true) continuous_const)

/-- The unperturbed parameter belongs to the selected neighborhood. -/
theorem mem_projectionGaugeNeighborhood {α : Type*}
    (p : α → Bool → ℝ →ᵇ Endo) (a₀ : α) : a₀ ∈ projectionGaugeNeighborhood p a₀ := by
  have he (b : Bool) : projectionCorrectionProfile (p a₀ b) (p a₀ b) = 0 := by
    apply BoundedContinuousFunction.ext
    intro s
    change (p a₀ b s-p a₀ b s)*(p a₀ b s+p a₀ b s-1) = 0
    simp
  change ‖projectionCorrectionProfile (p a₀ false) (p a₀ false)‖ < 1/2 ∧
    ‖projectionCorrectionProfile (p a₀ true) (p a₀ true)‖ < 1/2
  rw [he false, he true]
  simp only [BoundedContinuousFunction.norm_def, dist_self]
  norm_num

/-- The actual edge correction is uniformly small on the selected neighborhood. -/
theorem projectionGaugeNeighborhood_small {α : Type*}
    (p : α → Bool → ℝ →ᵇ Endo) (a₀ : α) (a : projectionGaugeNeighborhood p a₀)
    (b : Bool) (s : ℝ) :
    ‖projectionCorrectionProfile (p a₀ b) (p a.val b) s‖ ≤ 1/2 := by
  apply (BoundedContinuousFunction.norm_coe_le_norm _ s).trans
  cases b
  · exact a.property.1.le
  · exact a.property.2.le

variable [CompleteSpace V]

/-- The chosen family identifies the original weighted trace domains. -/
@[expose] def projectionGaugeFamily {α : Type*}
    (P : α → Planes) (p dp : α → Bool → ℝ →ᵇ Endo)
    (hSmooth : ∀ a b, ContDiff ℝ ∞ (p a b))
    (hDerivative : ∀ a b s, dp a b s = deriv (p a b) s)
    (hIdem : ∀ a b s, p a b s * p a b s = p a b s)
    (hPlane : ∀ a b s v, p a b s v = v ↔ v ∈ P a b s)
    (a₀ : α) (a : projectionGaugeNeighborhood p a₀) : WeightedSourceGauge (P a₀) (P a.val) := by
  let C (b : Bool) := projectionCorrectionProfile (p a₀ b) (p a.val b)
  let dC (b : Bool) := projectionCorrectionDerivativeProfile
    (p a₀ b) (p a.val b) (dp a₀ b) (dp a.val b)
  have hc (b : Bool) : ContDiff ℝ ∞ (C b) :=
    ((hSmooth a.val b).sub (hSmooth a₀ b)).mul
      (((hSmooth a₀ b).add (hSmooth a₀ b)).sub contDiff_const)
  have hdc (b : Bool) (s : ℝ) : dC b s = deriv (C b) s :=
    projectionCorrectionDerivativeProfile_apply _ _ _ _
      ((hSmooth a₀ b).differentiable (by simp))
      ((hSmooth a.val b).differentiable (by simp))
      (hDerivative a₀ b) (hDerivative a.val b) s
  let K := max ‖dC false‖ ‖dC true‖
  have hK : 0 ≤ K := (norm_nonneg (dC false)).trans (le_max_left _ _)
  have hD (b : Bool) (s : ℝ) : ‖deriv (C b) s‖ ≤ K := by
    rw [← hdc]
    exact (BoundedContinuousFunction.norm_coe_le_norm _ s).trans
      (by cases b with
        | false => exact le_max_left _ _
        | true => exact le_max_right _ _)
  have hSmall := projectionGaugeNeighborhood_small p a₀ a
  exact edgeWeightedSourceGauge (P a₀) (P a.val) (fun b ↦ C b) hc hSmall hK hD
    (fun b s v ↦ projectionCorrection_maps_iff (P a₀ b s) (P a.val b s)
      (p a₀ b s) (p a.val b s) (hIdem a₀ b s) (hIdem a.val b s)
      (hPlane a₀ b s) (hPlane a.val b s) (hSmall b s) v)

/-- The family keeps the same formula at every parameter. -/
theorem projectionGaugeFamily_forward {α : Type*}
    (P : α → Planes) (p dp : α → Bool → ℝ →ᵇ Endo)
    (hSmooth : ∀ a b, ContDiff ℝ ∞ (p a b))
    (hDerivative : ∀ a b s, dp a b s = deriv (p a b) s)
    (hIdem : ∀ a b s, p a b s * p a b s = p a b s)
    (hPlane : ∀ a b s v, p a b s v = v ↔ v ∈ P a b s)
    (a₀ : α) (a : projectionGaugeNeighborhood p a₀) :
    (projectionGaugeFamily P p dp hSmooth hDerivative hIdem hPlane a₀ a).forward.toFun =
      edgeGauge (fun b ↦ projectionCorrectionProfile (p a₀ b) (p a.val b)) := rfl

/-- The reverse family is the literal inverse of the selected forward family. -/
theorem projectionGaugeFamily_inverse {α : Type*}
    (P : α → Planes) (p dp : α → Bool → ℝ →ᵇ Endo)
    (hSmooth : ∀ a b, ContDiff ℝ ∞ (p a b))
    (hDerivative : ∀ a b s, dp a b s = deriv (p a b) s)
    (hIdem : ∀ a b s, p a b s * p a b s = p a b s)
    (hPlane : ∀ a b s v, p a b s v = v ↔ v ∈ P a b s)
    (a₀ : α) (a : projectionGaugeNeighborhood p a₀) :
    (projectionGaugeFamily P p dp hSmooth hDerivative hIdem hPlane a₀ a).inverse.toFun =
      fun z ↦ (edgeGauge (fun b ↦ projectionCorrectionProfile (p a₀ b) (p a.val b)) z).inverse := rfl

/-- The forward field is exactly the identity at the reference parameter. -/
theorem projectionGaugeFamily_base_forward {α : Type*}
    (P : α → Planes) (p dp : α → Bool → ℝ →ᵇ Endo)
    (hSmooth : ∀ a b, ContDiff ℝ ∞ (p a b))
    (hDerivative : ∀ a b s, dp a b s = deriv (p a b) s)
    (hIdem : ∀ a b s, p a b s * p a b s = p a b s)
    (hPlane : ∀ a b s v, p a b s v = v ↔ v ∈ P a b s) (a₀ : α) :
    (projectionGaugeFamily P p dp hSmooth hDerivative hIdem hPlane a₀
      ⟨a₀, mem_projectionGaugeNeighborhood p a₀⟩).forward.toFun = fun _ ↦ 1 := by
  rw [projectionGaugeFamily_forward]
  exact edgeGauge_projectionCorrection_self (fun b s ↦ p a₀ b s)

end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

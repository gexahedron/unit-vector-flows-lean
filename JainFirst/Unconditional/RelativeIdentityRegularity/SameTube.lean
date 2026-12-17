module

public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# Equality of the actual completed identity section on a retained tube

Off-shell equality on the dense smooth core identifies the completed section
on an open neighborhood. Thus its derivative is exactly the original regular
operator. No Fredholm hypothesis, change of weight, completed-space conjugacy,
or assumption of target surjectivity is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "State" => StripW1p δ planes 4
local notation "Target" => StripLp (E := E) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- Continuous completed sections with the same physical identity residual
on the dense core agree on their common open neighborhood. The state space,
weight, curved trace planes, maps and frames all come from the supplied S. -/
theorem sections_eqOn_of_identity_readout
    (A : StripData form) (S : SpatialStripTube I (M := M) δ planes)
    (f g : State → Target) {U : Set State} (hU : IsOpen U)
    (hUS : U ⊆ S.region) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hOrdinary : ∀ b ∈ S.core ∩ U, (f b : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z))
    (hIdentity : ∀ b ∈ S.core ∩ U, (g b : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z
        (continuationNativeResidual (ContinuationData.ofStripData A) (S.map b) z)) :
    EqOn g f U := by
  have hcore : EqOn g f (U ∩ S.core) := by
    intro b hb
    apply Lp.ext
    filter_upwards [hOrdinary b ⟨hb.2,hb.1⟩, hIdentity b ⟨hb.2,hb.1⟩]
      with z hOrd hId
    rw [hId, hOrd, identity_residual]
  have hdense : U ⊆ closure (U ∩ S.core) := fun b hb ↦
    hU.inter_closure ⟨hb, S.region_subset_closure_core (hUS hb)⟩
  exact hcore.of_subset_closure hg hf inter_subset_left hdense

/-- The derivative equality follows from an actual equality of completed
sections near the center, not from a formal identification of symbols. -/
theorem fderiv_eq_of_identity_readout
    (A : StripData form) (S : SpatialStripTube I (M := M) δ planes)
    (f g : State → Target) {U : Set State} (hU : IsOpen U) (h0 : (0 : State) ∈ U)
    (hUS : U ⊆ S.region) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hOrdinary : ∀ b ∈ S.core ∩ U, (f b : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z))
    (hIdentity : ∀ b ∈ S.core ∩ U, (g b : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z
        (continuationNativeResidual (ContinuationData.ofStripData A) (S.map b) z)) :
    fderiv ℝ g 0 = fderiv ℝ f 0 := by
  have hEq := sections_eqOn_of_identity_readout A S f g hU hUS hf hg hOrdinary hIdentity
  exact (hEq.eventuallyEq_of_mem (hU.mem_nhds h0)).fderiv_eq

/-- Surjectivity of the certified ordinary operator gives surjectivity of
the literal identity section on the same tube. There is no assumption of
Fredholmness or onto-ness for the target operator. -/
theorem identity_derivative_surjective_on_same_tube
    (A : StripData form) (S : SpatialStripTube I (M := M) δ planes)
    (f g : State → Target) {U : Set State} (hU : IsOpen U) (h0 : (0 : State) ∈ U)
    (hUS : U ⊆ S.region) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hOrdinary : ∀ b ∈ S.core ∩ U, (f b : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z (stripResidual A (S.map b) z))
    (hIdentity : ∀ b ∈ S.core ∩ U, (g b : Point → E) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • S.frame b z
        (continuationNativeResidual (ContinuationData.ofStripData A) (S.map b) z))
    {L : State →L[ℝ] Target} (hL : HasFDerivAt f L 0) (hOnto : Surjective L) :
    Surjective (fderiv ℝ g 0) := by
  rw [fderiv_eq_of_identity_readout A S f g hU h0 hUS hf hg hOrdinary hIdentity,
    hL.fderiv]
  exact hOnto

end JainFirst.Unconditional.RelativeIdentityRegularity

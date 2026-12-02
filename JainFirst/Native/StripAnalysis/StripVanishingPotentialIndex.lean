module

public import JainFirst.Native.StripAnalysis.JetOperatorCore
public import JainFirst.Native.StripAnalysis.Rellich
public import JainFirst.Native.BlockF2FibreTransport
public import TauCeti.Analysis.Fredholm.CompactPerturbation

/-!
# Uniformly vanishing zeroth-order terms in the weighted strip index

The completed operator is identified from its actual coefficient on each of
the three jet slots. A bounded zeroth-order coefficient with uniformly
vanishing tails is compact, so it leaves the Fredholm index unchanged. No
exponential rate is needed.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae)

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- Multiplication by the actual zeroth-order coefficient on the weighted value slot. -/
def stripPotentialOperator (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (S : Lp (V →L[ℝ] V) ∞ μStrip) :
    StripW1p δ planes p →L[ℝ] StripLp (E := V) p :=
  (Lp.operatorMultiplication p S).comp (stripGrowingValueL δ planes p)

/-- The pointwise differential `∂s + J ∂t + S` determines the sum of the actual
principal operator and the weighted multiplication operator. -/
theorem stripJetOperator_eq_constantPrincipal_add_potential
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : V →L[ℝ] V) (M : Lp (V × V × V →L[ℝ] V) ∞ μStrip)
    (S : Lp (V →L[ℝ] V) ∞ μStrip)
    (hcoeff : ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      M z q = q.2.1 + J q.2.2 + S z q.1) :
    stripJetOperator δ planes p M =
      stripConstantPrincipal J δ planes p + stripPotentialOperator δ planes p S := by
  ext1 v
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ planes p M v,
    stripConstantPrincipal_ae J δ planes p v,
    Lp.operatorMultiplication_ae S (stripGrowingValueL δ planes p v),
    stripGrowingValueL_ae δ planes p v,
    Lp.coeFn_add (stripConstantPrincipal J δ planes p v)
      (stripPotentialOperator δ planes p S v), hcoeff] with z hM hD hS hv hadd hc
  change stripJetOperator δ planes p M v z =
    (stripConstantPrincipal J δ planes p v + stripPotentialOperator δ planes p S v) z
  rw [hadd, Pi.add_apply, hM, hD]
  change M z (v.val z) =
    (v.val z).2.1 + J (v.val z).2.2 +
      Lp.operatorMultiplication p S (stripGrowingValueL δ planes p v) z
  rw [hS, hv, hc]

variable [FiniteDimensional ℝ V]

/-- Uniformly vanishing tails suffice for the whole integer Fredholm index.
The reference and the perturbed operator use the same growing weight and
the same moving boundary-condition completion. -/
theorem fredholm_index_stripJetOperator_of_vanishing_potential
    (δ : ℝ) (hδ : 0 ≤ δ) (planes : Bool → ℝ → Submodule ℝ V)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (J : V →L[ℝ] V) (M : Lp (V × V × V →L[ℝ] V) ∞ μStrip)
    (S : Lp (V →L[ℝ] V) ∞ μStrip)
    (hcoeff : ∀ᵐ z ∂μStrip, ∀ q : V × V × V,
      M z q = q.2.1 + J q.2.2 + S z q.1)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hlim : Tendsto ε atTop (𝓝 0))
    (htail : ∀ n : ℕ, ∀ᵐ z ∂μStrip, (n : ℝ) < |z.1| → ‖S z‖ ≤ ε n)
    (hFred : (stripConstantPrincipal J δ planes p).IsFredholm) :
    (stripJetOperator δ planes p M).IsFredholm ∧
      (stripJetOperator δ planes p M).index =
        (stripConstantPrincipal J δ planes p).index := by
  let : CompleteSpace (StripW1p δ planes p) := Submodule.topologicalClosure.completeSpace _
  have hcompact := isCompactOperator_stripGrowingValue_mul_of_vanishing
    δ hδ planes hp S ε hε hlim htail
  rw [stripJetOperator_eq_constantPrincipal_add_potential δ planes p J M S hcoeff]
  exact ⟨hFred.add_of_isCompactOperator hcompact,
    ContinuousLinearMap.index_add_of_isCompactOperator hFred hcompact⟩

end JainFirst.Native.StripAnalysis

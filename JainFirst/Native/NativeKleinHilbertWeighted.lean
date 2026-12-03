module

public import JainFirst.Native.WeightedAmbientHilbertAction
import all JainFirst.Native.WeightedAmbientHilbertAction

/-!
# Weighted approximation with a common companion field

Every companion reads the same ambient field and the same Hilbert direction.
The weighted action factors through the bounded continuous field norm. Thus
uniform approximation of the coefficients suffices; no derivative of the
approximating field occurs in this density argument.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {A V X ι : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [Fintype ι] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "AmbientEnd" => A →L[ℝ] A

/-- The finite weighted companion action on bounded continuous ambient
fields. This is the norm through which the approximation factors. -/
def weightedCompanionContinuousAction
    (u : ι → C(X, ℝ × A)) (R : ι → X →ᵇ (AmbientEnd →L[ℝ] V))
    (window : Lp ℝ p μ) : ((ℝ × A) →ᵇ AmbientEnd) →L[ℝ] Lp V p μ :=
  ∑ i, (applyWeightedCoefficient (V := V) window).comp
    ((((ContinuousLinearMap.smulRightL ℝ ℝ V) (1 : ℝ →L[ℝ] ℝ)).compLeftContinuousBounded X).comp
      ((BoundedContinuousFunction.applyCLM (R i)).comp
        (BoundedContinuousFunction.compContinuousCLM AmbientEnd ℝ (u i))))

/-- A single supported ambient field is read at all companion maps. -/
def weightedCompanionFieldAction (K : Compacts (ℝ × A))
    (u : ι → C(X, ℝ × A)) (R : ι → X →ᵇ (AmbientEnd →L[ℝ] V))
    (window : Lp ℝ p μ) : SmoothFields K →L[ℝ] Lp V p μ :=
  (weightedCompanionContinuousAction u R window).comp
    (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ)

omit [FiniteDimensional ℝ A] in
theorem weightedCompanionFieldAction_eq_sum (K : Compacts (ℝ × A))
    (u : ι → C(X, ℝ × A)) (R : ι → X →ᵇ (AmbientEnd →L[ℝ] V))
    (window : Lp ℝ p μ) :
    weightedCompanionFieldAction K u R window =
      ∑ i, weightedAmbientFieldAction K (u i) (R i) window := by
  apply ContinuousLinearMap.ext
  intro F
  simp only [weightedCompanionFieldAction, weightedCompanionContinuousAction,
    ContinuousLinearMap.comp_apply, sum_apply, weightedAmbientFieldAction]

omit [FiniteDimensional ℝ A] in
/-- The complete weighted sum has the literal pointwise action, with one
common field inside all companion evaluations. -/
theorem weightedCompanionFieldAction_ae (K : Compacts (ℝ × A))
    (u : ι → C(X, ℝ × A)) (R : ι → X →ᵇ (AmbientEnd →L[ℝ] V))
    (window : Lp ℝ p μ) (F : SmoothFields K) :
    weightedCompanionFieldAction K u R window F =ᵐ[μ]
      fun z ↦ window z • ∑ i, R i z (F (u i z)) := by
  rw [weightedCompanionFieldAction_eq_sum, sum_apply]
  refine (Lp.coeFn_finsetSum Finset.univ _).trans ?_
  have h := eventuallyEq_sum (s := Finset.univ)
    (fun i _ ↦ weightedAmbientFieldAction_ae K (u i) (R i) window F)
  refine h.trans (Eventually.of_forall fun z ↦ ?_)
  simp only [Finset.sum_apply, Finset.smul_sum]

omit [FiniteDimensional ℝ A] in
/-- Uniform convergence of the same ambient field implies convergence in
the weighted residual norm. The hypothesis contains no field derivatives. -/
theorem tendsto_weightedCompanionFieldAction_of_uniform
    (K : Compacts (ℝ × A))
    (u : ι → C(X, ℝ × A)) (R : ι → X →ᵇ (AmbientEnd →L[ℝ] V))
    (window : Lp ℝ p μ) {N : Type} {l : Filter N}
    (F : N → SmoothFields K) (F₀ : SmoothFields K)
    (hF : Tendsto (fun n ↦ ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ (F n)) l
      (𝓝 (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ F₀))) :
    Tendsto (fun n ↦ weightedCompanionFieldAction K u R window (F n)) l
      (𝓝 (weightedCompanionFieldAction K u R window F₀)) :=
  ((weightedCompanionContinuousAction u R window).continuous.tendsto _).comp hF

/-- The common symmetric action of every supported smooth field belongs
to the range closure of the original Hilbert family, at every onto
parameter reparametrization derivative. -/
theorem mem_closure_range_weightedCompanionHilbertAction
    (K : Compacts (ℝ × A))
    (u : ι → C(X, ℝ × A)) (R : ι → X →ᵇ (AmbientEnd →L[ℝ] V))
    (window : Lp ℝ p μ)
    (T : HilbertParameters →L[ℝ] HilbertParameters) (hT : Surjective T)
    (F : SmoothFields K) :
    weightedCompanionFieldAction K u R window F ∈
      closure (range ((weightedCompanionFieldAction K u R window).comp
        ((smoothAmbientHilbertMap K).comp T))) := by
  have hF := mem_closure_image
    ((weightedCompanionFieldAction K u R window).continuous.continuousAt (x := F))
    (denseRange_smoothAmbientHilbertMap K F)
  apply closure_mono _ hF
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨b, rfl⟩ := hT a
  exact ⟨b, rfl⟩

/-- The positive-radius Hilbert ball chart preserves this weighted
approximation at each actual parameter. -/
theorem mem_closure_range_weightedCompanionHilbertBallAction
    (K : Compacts (ℝ × A))
    (u : ι → C(X, ℝ × A)) (R : ι → X →ᵇ (AmbientEnd →L[ℝ] V))
    (window : Lp ℝ p μ) {r : ℝ} (hr : 0 < r)
    (b : HilbertParameters) (F : SmoothFields K) :
    weightedCompanionFieldAction K u R window F ∈
      closure (range ((weightedCompanionFieldAction K u R window).comp
        ((smoothAmbientHilbertMap K).comp
          (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : HilbertParameters) r) b)))) :=
  mem_closure_range_weightedCompanionHilbertAction K u R window _
    (surjective_fderiv_univBall hr b) F

end JainFirst.Native.Slice.Block.F3

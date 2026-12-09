module

public import JainFirst.StripSectionCayleyDerivative
public import JainFirst.StripParameterApproximation
import all JainFirst.StripSectionConstraints
import all TauCeti.Analysis.Distribution.TestFunction.Banach

/-!
# Smooth Cayley parameter terms in `Lᵖ`

At a fixed map and `Lᵖ` derivative factor, the actual rational compatible chart
defines a norm-smooth `Lᵖ` term. Its derivative is identified with the chart
velocity, and every supported compatible boundary-vanishing test term is an
exact image of that derivative. This addresses the parameter direction;
joint smoothness in the weighted geometric state chart is separate.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {S X V : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {K : Compacts X}
  (σ : X → SymplecticForm V) (J : X → AlmostComplexStructure V) (Z : Set X)

local notation "A" => fun x ↦ LinearMap.toContinuousLinearMap
  (AlmostComplexStructure.toLinearMap (J x))
local notation "P" => cayleySectionDirections (k := k) (K := K) σ J Z

variable (hA : ContDiff ℝ k (fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap))
  {u : S → X} (hu : Continuous u)
  {w : S → V} (hw : MemLp w p μ)

/-- The actual inverse-Cayley structure increment applied to the fixed strip factor. -/
def nonlinearCayleyAction (C : P) : Lp V p μ :=
  supportedAction hu hw (sectionInverseCayley hA C.val)

/-- The nonlinear parameter term has its actual fibrewise formula almost everywhere. -/
theorem nonlinearCayleyAction_ae (C : P) (hC : ∀ x, IsUnit (1 - C.val x)) :
    nonlinearCayleyAction σ J Z hA hu hw C =ᵐ[μ] fun z ↦
      (inverseCayleyFormula (A (u z)) (C.val (u z)) - A (u z)) (w z) := by
  simpa only [nonlinearCayleyAction, sectionInverseCayley_apply hA C.val hC] using
    coeFn_supportedAction hu hw (sectionInverseCayley hA C.val)

/-- The genuine Cayley parameter term is smooth in the `Lᵖ` norm on its full
pointwise invertibility domain, without any Taylor remainder premise. -/
theorem contDiffAt_nonlinearCayleyAction {C : P} {n : WithTop ℕ∞}
    (hC : ∀ x, IsUnit (1 - C.val x)) :
    ContDiffAt ℝ n (nonlinearCayleyAction σ J Z hA hu hw) C := by
  have hs : ContDiffAt ℝ n (fun D : P ↦ sectionInverseCayley hA D.val) C :=
    (contDiffAt_sectionInverseCayley hA hC).comp (f := fun D : P ↦ D.val) C
      (P).subtypeL.contDiff.contDiffAt
  exact (supportedAction hu hw).contDiff.contDiffAt.comp
    (f := fun D : P ↦ sectionInverseCayley hA D.val) C hs

/-- The parameter action supplied by the chart's actual velocity. -/
def cayleyParameterAction (hJ : ∀ x, (σ x).Invariant (J x)) : P →L[ℝ] Lp V p μ :=
  (supportedAction hu hw).comp
    ((P).subtypeL.comp (sectionCayleyVelocityEquiv σ J Z hJ hA).toContinuousLinearMap)

/-- The actual nonlinear `Lᵖ` term has precisely `cayleyParameterAction` as its
Fréchet derivative at the base parameter. -/
theorem hasFDerivAt_nonlinearCayleyAction_zero (hJ : ∀ x, (σ x).Invariant (J x)) :
    HasFDerivAt (nonlinearCayleyAction (K := K) σ J Z hA hu hw)
      (cayleyParameterAction (K := K) σ J Z hA hu hw hJ) (0 : P) := by
  convert (supportedAction hu hw).hasFDerivAt.comp (0 : P)
    (hasFDerivAt_sectionInverseCayley_directions_zero σ J Z hJ hA) using 1
  all_goals ext C; rfl

/-- Every compatible test with the prescribed support and exact boundary vanishing
is an exact image of the chart derivative. The fibre form and structure may vary. -/
theorem exact_lift_cayleyParameterAction (hJ : ∀ x, (σ x).Invariant (J x))
    {Y : X → V →L[ℝ] V} (hY : ContDiff ℝ k Y) (hYK : tsupport Y ⊆ K)
    (hYZ : EqOn Y 0 Z)
    (hYJ : ∀ x, (Y x).toLinearMap ∈ (σ x).compatibleTangentSpace (J x)) :
    ∃ C : P, cayleyParameterAction σ J Z hA hu hw hJ C =ᵐ[μ]
      fun z ↦ Y (u z) (w z) := by
  let Yb : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K :=
    NormedContDiffMapSupportedIn.ofContDiffMapSupportedIn
      ⟨Y, hY, fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hYK h))⟩
  have hYb : (Yb : X → V →L[ℝ] V) = Y := by
    dsimp only [Yb]
    rw [NormedContDiffMapSupportedIn.coe_ofContDiffMapSupportedIn]
    rfl
  have hdir : Yb ∈ P := by
    rw [mem_cayleySectionDirections]
    refine ⟨fun x ↦ ?_, by simpa only [hYb] using hYZ⟩
    have ht := SymplecticForm.compatibleTangentSpace_le_tangentSpace (hYJ x)
    simpa only [hYb, LinearMap.mem_selfAdjointSubmodule] using
      And.intro ht (((σ x).mem_compatibleTangentSpace_iff_isSelfAdjoint ht).1 (hYJ x))
  let D : P := ⟨Yb, hdir⟩
  refine ⟨(sectionCayleyVelocityEquiv σ J Z hJ hA).symm D, ?_⟩
  change supportedAction hu hw
    (sectionCayleyVelocityEquiv σ J Z hJ hA
      ((sectionCayleyVelocityEquiv σ J Z hJ hA).symm D)).val =ᵐ[μ] _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  simpa only [D, hYb] using coeFn_supportedAction hu hw Yb

end JainFirst.UREG

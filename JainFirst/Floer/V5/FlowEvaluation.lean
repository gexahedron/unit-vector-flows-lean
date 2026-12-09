module

public import JainFirst.Floer.V5.FlowFiniteEdges
public import JainFirst.J0EquivariantSubmersion
public import JainFirst.ParametricTransversality
import all JainFirst.Floer.V5.FlowFiniteEdges
import all JainFirst.Floer.V5.GeometricPremises
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-!
# Evaluation against flow constraints

A submersive disc evaluation stays submersive after a finite edge time map. Its
incidence derivative against any smooth stable or unstable parametrization is onto.
Smooth equivariant evaluation over a translation group supplies the single-evaluation
hypothesis without choosing a generic value.

For joint constraints, a finite-dimensional smooth universal equation whose parameter
directions span every target direction has a dense residual set of regular parameters.
This specializes the existing parametric transversality theorem; it does not construct
the universal equation for native multiply marked or repeated-disc configurations.
Those charts and the spanning parameter directions remain explicit open inputs.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

private theorem surjective_incidence {U W Z : Type*}
    [AddCommGroup U] [TopologicalSpace U] [Module ℝ U]
    [AddCommGroup W] [TopologicalSpace W] [Module ℝ W]
    [AddCommGroup Z] [TopologicalSpace Z] [Module ℝ Z] [IsTopologicalAddGroup Z]
    (A : U →L[ℝ] Z) (B : W →L[ℝ] Z) (hA : Surjective A) :
    Surjective (A.coprod (-B)) := by
  intro z
  obtain ⟨u, hu⟩ := hA z
  exact ⟨(u, 0), by simpa using hu⟩

section Native

variable {V E : Type} [Fintype V] [Fintype E]
  {F : FlowData (V := V) (E := E)}
  {B H U : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace H] {J : ModelWithCorners ℝ B H}
  [TopologicalSpace U] [ChartedSpace H U]

/-- Submersive disc evaluation remains submersive after the prescribed finite edge
time map on the actual brane. This is valid at zero length as well. -/
theorem regularPoint_edgeFlow_evaluation (hF : SmoothFlows F) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port) (s t : ℝ)
    {ev : U → braneSpace V E (V2.decoration (S.left X p))} {u : U}
    (hev : IsRegularPoint J (braneModel V E (V2.decoration (S.left X p))) ev u) :
    IsRegularPoint J (braneModel V E (V2.decoration (S.left X p)))
      (edgeFlow F n X S p s t ∘ ev) u := by
  let e := hF.edgeFlowDiffeomorph n X S p s t
  have he : IsRegularPoint (braneModel V E (V2.decoration (S.left X p)))
      (braneModel V E (V2.decoration (S.left X p))) e (ev u) :=
    isRegularPoint_iff.2 (e.isInvertible_mfderiv (x := ev u) (by simp)).surjective
  exact he.comp hev

/-- At a matching endpoint, the derivative of evaluation versus a stable or unstable
parametrization is onto. Submersivity of the actual disc evaluation is an open input;
no transversality assumption on the constraint parametrization is needed. -/
theorem edgeFlow_incidence_surjective (hF : SmoothFlows F) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port) (s t : ℝ)
    {ev : U → braneSpace V E (V2.decoration (S.left X p))} {u : U}
    (hev : IsRegularPoint J (braneModel V E (V2.decoration (S.left X p))) ev u)
    {C H' W : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
    [TopologicalSpace H'] (L : ModelWithCorners ℝ C H')
    [TopologicalSpace W] [ChartedSpace H' W]
    (i : W → braneSpace V E (V2.decoration (S.left X p))) (w : W)
    (_hmatch : edgeFlow F n X S p s t (ev u) = i w) :
    Surjective ((mfderiv J (braneModel V E (V2.decoration (S.left X p)))
      (edgeFlow F n X S p s t ∘ ev) u).coprod
      (-(mfderiv L (braneModel V E (V2.decoration (S.left X p))) i w))) :=
  surjective_incidence _ _
    (isRegularPoint_iff.1 (regularPoint_edgeFlow_evaluation hF n X S p s t hev))

end Native

section Equivariant

variable {B C H H' G U : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
  {I : ModelWithCorners ℝ B H}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [TopologicalSpace H']
  {J : ModelWithCorners ℝ C H'}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [TopologicalSpace U] [ChartedSpace H' U]
  [MulAction G U] [ContMDiffSMul I J 1 G U]

/-- The smooth equivariant single-evaluation theorem from J0R gives incidence
transversality against every parametrized constraint, including stable and unstable
manifolds. The source manifold and smooth evaluation must still be instantiated. -/
theorem equivariantEvaluation_incidence_surjective (ev : U → G)
    (hev : MDifferentiable J I ev) (heq : ∀ (g : G) u, ev (g • u) = g * ev u)
    (u : U) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : Z →L[ℝ] TangentSpace I (ev u)) :
    Surjective ((mfderiv J I ev u).coprod (-B)) :=
  surjective_incidence _ _
    (isRegularPoint_iff.1 (isRegularPoint_equivariantEvaluation ev hev heq u))

end Equivariant

section Generic

variable {U P Z : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Joint finite-dimensional incidence equations are regular for a dense residual
set of parameters when their actual parameter directions span the target at solutions.
Smooth charts, the equation and the spanning condition are explicit open hypotheses. -/
theorem residual_regular_finiteFlowIncidence {f : U × P → Z} {c : Z}
    (hf : ContDiff ℝ ∞ f)
    (hparam : ∀ z, f z = c →
      Surjective ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ U P))) :
    (∀ᶠ p in residual P, IsRegularParameter f c p) ∧
      Dense {p | IsRegularParameter f c p} := by
  have htotal z (hz : f z = c) : Surjective (fderiv ℝ f z) := by
    intro y
    obtain ⟨p, hp⟩ := hparam z hz y
    exact ⟨(0, p), by simpa using hp⟩
  have hres : ∀ᶠ p in residual P, IsRegularParameter f c p :=
    mem_residual_setOf_isRegularParameter (fun _ _ ↦ hf.contDiffAt)
      (fun z _ ↦ ContinuousLinearMap.isFredholm_of_finiteDimensional
        ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ U P)))
      htotal (fun _ _ ↦ by simp)
  exact ⟨hres, dense_of_mem_residual hres⟩

end Generic

end JainFirst.Floer.V5

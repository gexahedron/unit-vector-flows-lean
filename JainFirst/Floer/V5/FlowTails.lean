module

public import JainFirst.Floer.V5.FlowFiniteEdges
public import JainFirst.Floer.V5.FlowMorseBreaking
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import all JainFirst.Floer.V5.FlowCoherentData
import all JainFirst.Floer.V5.FlowFiniteEdges
import all JainFirst.Floer.V5.FlowMorseBreaking
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5_1.FlowCoherence
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Exact pure-flow tails of the native edge evolution

The positive metric in `MorseFlows` forces equality of edge and pure vector fields
outside a compact time interval. ODE uniqueness then identifies the entire distant
part of a native edge with the autonomous flow of the SAME pure field, after a fixed
initial evolution. Thus applying pure Morse breaking to these tails does not replace
the native fields by an independently chosen Morse system.

Existence of compatible Morse--Smale data, and compactification with varying disc
endpoints, are separate obligations.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]
  {F : FlowData (V := V) (E := E)}

/-- Every actual smooth pure field is complete on its compact parameter manifold. -/
theorem SmoothFlows.complete_pure (hF : SmoothFlows F) (X : Option V2.Label) :
    IsCompleteVectorField (F.pure X) :=
  isCompleteVectorField_of_compactSpace ((hF.1 X).of_le (by simp))

private theorem isMIntegralCurve_pure (hF : SmoothFlows F) (X : Option V2.Label)
    (a : braneSpace V E (V2.decoration X)) :
    IsMIntegralCurve (fun t ↦ flowOf (F.pure X) t a) (F.pure X) := by
  rw [flowOf_eq_globalFlow ((hF.1 X).of_le (by simp)) (hF.complete_pure X)]
  exact isMIntegralCurve_globalFlow _ (hF.complete_pure X) a

/-- Beyond one fixed positive time, a native edge is exactly a pure trajectory
following its initial finite evolution. The cutoff is independent of the initial point
and of the remaining length. Both `SmoothFlows` and `MorseFlows` remain open inputs. -/
theorem SmoothFlows.exists_edgeFlow_pure_tail {G : Graph V E} {g : TorusPlacement E}
    {D : HybridFloerGeometry G g} (hF : SmoothFlows F) (hM : MorseFlows D F) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port) :
    ∃ R > (0 : ℝ), ∀ t, 0 ≤ t →
      ∀ a : braneSpace V E (V2.decoration (S.left X p)),
        edgeFlow F n X S p 0 (R + t) a =
          flowOf (F.pure (S.left X p)) t (edgeFlow F n X S p 0 R a) := by
  obtain ⟨R₀, hR₀, htail⟩ := hM.exists_tail_eq_pure n X S p
  let R := R₀ + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hlate (t : ℝ) (ht : 0 ≤ t)
      (a : braneSpace V E (V2.decoration (S.left X p))) :
      edgeFlow F n X S p R (R + t) a = flowOf (F.pure (S.left X p)) t a := by
    let γ := fun u ↦ flowOf (F.pure (S.left X p)) (u - R) a
    have hγ : IsMIntegralCurve γ (F.pure (S.left X p)) := by
      simpa only [γ, Function.comp_def, sub_eq_add_neg] using
        (isMIntegralCurve_pure hF (S.left X p) a).comp_add (-R)
    have hderiv u (hu : u ∈ Ioo (R - 1 / 2) (R + t + 1)) :
        HasMFDerivAt 𝓘(ℝ) (braneModel V E (V2.decoration (S.left X p))) γ u
          ((1 : ℝ →L[ℝ] ℝ).smulRight (F.vector n X S p u (γ u))) := by
      have hu₀ : R₀ < |u| := by
        have hpos : 0 < u := by dsimp [R] at hu; linarith [hu.1]
        rw [abs_of_pos hpos]
        dsimp [R] at hu
        linarith [hu.1]
      rw [htail u hu₀]
      exact hγ u
    have heq := timeDependentFlowOf_eq_of_hasMFDerivAt
      ((hF.2 n X S p).of_le (by simp)) hderiv
      (show R ∈ Ioo (R - 1 / 2) (R + t + 1) by constructor <;> linarith)
      (show R + t ∈ Ioo (R - 1 / 2) (R + t + 1) by constructor <;> linarith)
    simpa only [edgeFlow, γ, sub_self, flowOf_zero, add_sub_cancel_left] using heq
  refine ⟨R, hR, fun t ht a ↦ ?_⟩
  calc
    edgeFlow F n X S p 0 (R + t) a =
        edgeFlow F n X S p R (R + t) (edgeFlow F n X S p 0 R a) :=
      (timeDependentFlowOf_trans (hF.complete_edgeSuspension n X S p)
        ((hF.2 n X S p).of_le (by simp)) 0 R (R + t) a).symm
    _ = _ := hlate t ht _

/-- With the exact V5.1 coherence guard, distant native edges use precisely the
support flow in the Morse breaking and gluing theorems, for either torus decoration.
Adaptedness of that SAME pure field is an explicit additional open hypothesis. -/
theorem SmoothFlows.exists_edgeFlow_pureSupport_tail {G : Graph V E} {g : TorusPlacement E}
    {D : HybridFloerGeometry G g} (hF : SmoothFlows F) (hM : MorseFlows D F)
    (hC : V5_1.FlowCoherence F) (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (S : TreedShape n) (p : S.Port)
    (hX : IsAdaptedPseudoGradient (pureModelFunction D.morse (V2.decoration (S.left X p)))
      (pureModelVector F (V2.decoration (S.left X p)))) :
    ∃ R > (0 : ℝ), ∀ t, 0 ≤ t →
      ∀ a : braneSpace V E (V2.decoration (S.left X p)),
        edgeFlow F n X S p 0 (R + t) a =
          pureSupportFlow hX t (edgeFlow F n X S p 0 R a) := by
  obtain ⟨R, hR, ht⟩ := hF.exists_edgeFlow_pure_tail hM n X S p
  have hP : F.pure (S.left X p) = pureSupportVector F (V2.decoration (S.left X p)) := by
    change F.pure (S.left X p) = F.pure (some (V2.decoration (S.left X p)))
    exact eq_of_heq (hC.1 _ _ rfl)
  refine ⟨R, hR, fun t ht₀ a ↦ ?_⟩
  rw [ht t ht₀ a, hP]
  exact pureSupportFlow_eq_flowOf hF hX t _

end JainFirst.Floer.V5

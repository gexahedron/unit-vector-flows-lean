module

public import JainFirst.Floer.RoundDiscProductTrineEquatorEndpoint
public import JainFirst.Floer.RoundDiscProductTrineEquatorAcceptance
import all JainFirst.Floer.RoundDiscEndpointChart
import all JainFirst.Floer.RoundDiscProductTrineEquatorAcceptance
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance

/-! Revision-43 endpoint names are preserved by the newer complete literal
classwise theorem. No earlier physical witness or transport API is replaced. -/

public noncomputable section

open Complex Function Manifold Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "Jₑ" => TiltedTorus.sphereStructure
local notation "Jₚ" => discProductStructure triangleProductStructure Jₑ
local notation "Β(" i "," a ")" => roundDiscProductConstantClass (roundDiscSphereEquatorPoint a) (trineDiagonalBasis i)
local notation "L" => Set.prod triangle roundDiscSphereEquator

/-- The actual product evaluation point. -/
def roundTrineEquatorEndpointValue (p : triangle) (a : Circle) : L :=
  ⟨(p.val, (roundDiscSphereEquatorPoint a).val), p.property, (roundDiscSphereEquatorPoint a).property⟩

/-- The original revision-43 fibre interface follows from full current classwise acceptance. -/
theorem roundTrineEquatorEndpointAcceptance_at_point (hq : 2 < q) (i : Fin 3)
    (a : Circle) (p : triangle)
    (v : DiscEvaluationFiber Jₚ Β(i,a) (roundTrineEquatorEndpointValue p a)) :
    ∃ u : MarkedDisc Jₚ 1 Β(i,a),
      (Quotient.mk _ u : DiscModuli Jₚ 1 Β(i,a)) = v.val ∧
      u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
      DiscEndpointChart roundTrineEquatorEndpointBrane Jₚ u
        (roundTrineEquatorEndpointValue p a) (q : ℝ≥0∞) := by
  exact (roundTrineEquatorEndpointAcceptance hq i a (roundTrineEquatorEndpointValue p a)).2.2 v

/-- Keep the complete original revision-43 fibre interface at every actual point. -/
theorem roundTrineEquatorEndpointAcceptance_in_trineClass (hq : 2 < q) (i : Fin 3)
    (a₀ : Circle) (p : L) :
    ∀ v : DiscEvaluationFiber Jₚ Β(i,a₀) p,
      ∃ u : MarkedDisc Jₚ 1 Β(i,a₀),
        (Quotient.mk _ u : DiscModuli Jₚ 1 Β(i,a₀)) = v.val ∧
        u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
        DiscEndpointChart roundTrineEquatorEndpointBrane Jₚ u p (q : ℝ≥0∞) := by
  exact (roundTrineEquatorEndpointAcceptance hq i a₀ p).2.2

end JainFirst.NativeInterface.V2

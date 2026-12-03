module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscActiveInversionAcceptance
import all JainFirst.Floer.RoundDiscProductClasswiseAcceptance
import all JainFirst.Floer.DiscPotential
import all JainFirst.Native.SliceTorusBubbles

/-! Full endpoint acceptance for the original unrotated lower Clifford
brane. Each *actual* Maslov-two evaluation fibre comes from one of its
six known round hemisphere classes. No claim is made for different
brane or complex structure data. -/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.Slice.Block
open scoped ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 100000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "T" => cliffordTorus (Fin 3)
local notation "J₀" => potentialProductStructure (Fin 3)
local notation "B" => lowerBrane (0 : ℝ)

/-- The support classification applies exactly when there is a genuine
marked disc in the evaluation fibre. -/
theorem roundTorusMovingHemisphereDiscRealizedMaslovTwoClass
    {α : DiscClass T} {p : T} (hα : Torus.maslov α = 2) (v : DiscEvaluationFiber J₀ α p) :
    ∃ k : Fin 3 × Bool, α = Torus.hemisphere k := by
  obtain ⟨u, _⟩ := Quotient.exists_rep v.val
  have hμ : Torus.maslov u.map.val.relClass = 2 := (congrArg Torus.maslov u.class_eq).trans hα
  obtain ⟨k, hk⟩ := Torus.support u.map hμ
  exact ⟨k, u.class_eq.symm.trans hk⟩

private theorem classwise_lower (hq : 2 < q) (p : T) (α : DiscClass T)
    (hα : Torus.maslov α = 2) :
    DiscEndpointClasswiseAcceptance (L := T) B J₀ α p (q : ℝ≥0∞) := by
  have hqA : JainFirst.NativeInterface.AdmissibleExponent (q : ℝ≥0∞) :=
    ⟨by exact_mod_cast hq, ENNReal.coe_lt_top⟩
  refine ⟨roundTorusMovingHemisphereDiscLower_support, hqA, ?_⟩
  intro v
  obtain ⟨k, hk⟩ := roundTorusMovingHemisphereDiscRealizedMaslovTwoClass hα v
  have H : DiscEndpointClasswiseAcceptance (L := T) B J₀ α p (q : ℝ≥0∞) := by
    rw [hk]
    exact roundTorusMovingHemisphereDiscEndpointAcceptance_hemisphere hq k p
  exact H.2.2 v

/-- The complete original lower Clifford endpoint predicate: this includes
all its actual Maslov-two marked discs, not just a supplied class. -/
theorem roundTorusMovingHemisphereDiscEndpointAcceptance_lower (hq : 2 < q) (p : T) :
    DiscEndpointAcceptance (L := T) B J₀ Torus.maslov p (q : ℝ≥0∞) := by
  have hqA : JainFirst.NativeInterface.AdmissibleExponent (q : ℝ≥0∞) :=
    ⟨by exact_mod_cast hq, ENNReal.coe_lt_top⟩
  exact (discEndpointAcceptance_iff_classwise (L := T) B J₀ Torus.maslov p (q : ℝ≥0∞)).2
    ⟨roundTorusMovingHemisphereDiscLower_support, hqA, classwise_lower hq p⟩

end JainFirst.NativeInterface.V2

module

public import JainFirst.Pairwise.GraphStageNativeFibre
public import JainFirst.Pairwise.GraphStageRoundPotential
import all JainFirst.Pairwise.GraphStageRoundPotential

/-!
# The original stage disc potential with its actual determinant Maslov

This computes the existing `discPotential` with the original integer
graph-brane coefficient image and the original determinant winding.
Finiteness and the Maslov calibration are conclusions of the preceding
geometry. Every complete round stage potential vanishes in characteristic
two; the fully replaced stage has zero potential for every tame or untame
almost complex structure and in every coefficient characteristic because
its actual Maslov homomorphism has no value two on any full class.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeGraphStage

open Floer Floer.V4 GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

variable {K : Type} [Field K]

/-- Every member of the entire original actual-Maslov-two fibre has
the reciprocal of its original global edge coefficient. -/
theorem maslovTwoFibre_weight (s : Finset E) (f : E → Kˣ) (p : edgeStage s)
    (u : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p) :
    ((unitBranes G φ f (some s)).evaluate u.1.val).toMul =
      (f (maslovTwoFibreEquiv G φ s p u).1.val.1)⁻¹ := by
  rw [unitBranes_stage_weight, maslovTwoFibreEquiv_class G φ s p u,
    stageUpperDiscUnitWeight_hemisphere]

/-- The existing original `discPotential`, using the actual determinant
Maslov homomorphism, equals the complete original computed count. -/
theorem discPotential_eq_count (s : Finset E) (f : E → Kˣ) (p : edgeStage s) :
    discPotential (potentialProductStructure (Dart E)) (unitBranes G φ f (some s))
      (mixedStageDiscMaslov G φ (some s)) p = graphStageRoundWeightedCount G φ s f p :=
  graphStageRoundDiscPotential_eq_count G φ s f (mixedStageDiscMaslov G φ (some s))
    (maslov_two_iff_degree_one G φ s) p

/-- Exact full native disc-potential formula in any characteristic,
retaining both hemispheres at both darts of every unreplaced edge. -/
theorem discPotential_eq_sum (s : Finset E) (f : E → Kˣ) (p : edgeStage s) :
    discPotential (potentialProductStructure (Dart E)) (unitBranes G φ f (some s))
      (mixedStageDiscMaslov G φ (some s)) p =
      ∑ d : StageEquatorDart s, ∑ _k : Bool, (((f d.val.1)⁻¹ : Kˣ) : K) := by
  rw [discPotential_eq_count, graphStageRoundWeightedCount_eq_sum]

/-- The complete original actual-Maslov potential is independent of
the chosen evaluation point of the original stage. -/
theorem discPotential_independent (s : Finset E) (f : E → Kˣ)
    (p q : edgeStage s) :
    discPotential (potentialProductStructure (Dart E)) (unitBranes G φ f (some s))
      (mixedStageDiscMaslov G φ (some s)) p =
    discPotential (potentialProductStructure (Dart E)) (unitBranes G φ f (some s))
      (mixedStageDiscMaslov G φ (some s)) q := by
  rw [discPotential_eq_count, discPotential_eq_count]
  exact graphStageRoundWeightedCount_independent G φ s f p q

/-- The complete original round stage potential vanishes in
characteristic two with no supplied Maslov calibration and no flow
equation on the fixed global edge units. -/
theorem discPotential_eq_zero [CharP K 2] (s : Finset E) (f : E → Kˣ)
    (p : edgeStage s) :
    discPotential (potentialProductStructure (Dart E)) (unitBranes G φ f (some s))
      (mixedStageDiscMaslov G φ (some s)) p = 0 := by
  rw [discPotential_eq_count]
  exact graphStageRoundWeightedCount_eq_zero G φ s f p

/-- The same already selected generic circulation gives zero actual
native disc potential at every original graph stage and evaluation. -/
theorem discPotential_generic_eq_zero (hb : G.Bridgeless) (s : Finset E)
    (p : edgeStage s) :
    discPotential (potentialProductStructure (Dart E))
      (unitBranes G φ (GenericCirculation.circulation G hb) (some s))
      (mixedStageDiscMaslov G φ (some s)) p = 0 :=
  discPotential_eq_zero G φ s (GenericCirculation.circulation G hb) p

/-- At the final stage the entire original actual-Maslov-two fibre is
empty for every target structure, because no relative class has index two. -/
instance univ_maslovTwoFibre_isEmpty
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (p : edgeStage (Finset.univ : Finset E)) :
    IsEmpty (MaslovTwoEvaluationFiber J
      (mixedStageDiscMaslov G φ (some Finset.univ)) p) :=
  isEmpty_maslovTwoEvaluationFiber J (mixedStageDiscMaslov G φ (some Finset.univ)) p
    (univ_maslov_ne_two G φ)

/-- The final-stage potential vanishes for any coefficient field and
any target structure, using the same actual Maslov and original brane. -/
theorem univ_discPotential_eq_zero
    (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (f : E → Kˣ) (p : edgeStage (Finset.univ : Finset E)) :
    discPotential J (unitBranes G φ f (some Finset.univ))
      (mixedStageDiscMaslov G φ (some Finset.univ)) p = 0 :=
  Floer.discPotential_eq_zero J (unitBranes G φ f (some Finset.univ))
    (mixedStageDiscMaslov G φ (some Finset.univ)) p (univ_maslov_ne_two G φ)

end JainFirst.Pairwise.NativeGraphStage

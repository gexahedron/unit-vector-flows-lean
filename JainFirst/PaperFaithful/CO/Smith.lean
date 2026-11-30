module

public import JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.CO.GraphTorus
import all JainFirst.Floer.V2.Perturbations

/-!
# Smith C's injectivity consequence on the actual two count maps

AD09 (adaptation): `GraphSmithCTransfer` states precisely the injectivity consequence
of Smith v4 Theorem C (PDF p. 6), for `I=0`, on the actual counted maps of this `D`.
It includes every ground-field subspace, as in the source. It is not a premise of
generation or of a mirror endomorphism comparison. Its weighted-native realization
still requires the identification with Smith's maps and Remark 1.16(iii).

The map definitions are already fixed by `GraphMaps`; no arrow named CO can be supplied
independently here. Applying the normalized completed count theorem discharges the
injectivity input to this source rule. Theorem C, its internal filtered comparison and
the Smith square are not assumed as three independent facts.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.PaperFaithful.CO

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- AD09, adaptation: the exact subspace injectivity consequence of Smith Theorem C.
For a native application the two arrows must be the actual maps below. -/
def SmithCTransfer {k Q B H : Type} [Field k]
    [AddCommGroup Q] [Module k Q] [AddCommGroup B] [Module k B]
    [AddCommGroup H] [Module k H] (completed : Q →ₗ[k] B) (co : Q →ₗ[k] H) : Prop :=
  ∀ V : Submodule k Q,
    Function.Injective (completed ∘ₗ V.subtype) → Function.Injective (co ∘ₗ V.subtype)

/-- AD09, adaptation: the whole-source specialization of the exact source subspace rule. -/
theorem injective_of_smithCTransfer {k Q B H : Type} [Field k]
    [AddCommGroup Q] [Module k Q] [AddCommGroup B] [Module k B]
    [AddCommGroup H] [Module k H] (completed : Q →ₗ[k] B) (co : Q →ₗ[k] H)
    (h : SmithCTransfer completed co) (hc : Function.Injective completed) :
    Function.Injective co := by
  have ht := h ⊤ (hc.comp (Submodule.subtype_injective _))
  intro a b hab
  have he := ht (show (co ∘ₗ (⊤ : Submodule k Q).subtype) ⟨a, by simp⟩ =
      (co ∘ₗ (⊤ : Submodule k Q).subtype) ⟨b, by simp⟩ from hab)
  exact congrArg Subtype.val he

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

local instance smithUniversalGenerators :
    ∀ X Y : Unit, Fintype ((universalGeometry G D).Generators X Y) :=
  fun _ _ ↦ inferInstanceAs (Fintype (D.Generators none none))

local instance smithSourceGenerators :
    ∀ X Y : V2.Label, Fintype ((sourceGeometry G D).Generators X Y) :=
  fun X Y ↦ inferInstanceAs (Fintype (D.Generators (some X) (some Y)))

variable (pole : Dart E → UnitSphere)
  (fT : PositiveRigidFiniteness (universalGeometry G D))
  (hT : V3.CountParity (universalGeometry G D) fT)
  (hbT : RingWeightedBoundary (universalGeometry G D) fT (universalWeight G q βV βE))
  (PT : DiscChoices (universalGeometry G D))
  (fCOT : IncidenceFinite (universalGeometry G D) PT (quantumIncidence pole))
  (hCOTpar : CO.CountParity (universalGeometry G D) PT (quantumIncidence pole) fCOT
    (universalWeight G q βV βE))
  (hCOTbdy : ClosedOpenBoundary (universalGeometry G D) PT (quantumIncidence pole) fCOT
    (universalWeight G q βV βE) (universalCategory G q βV βE D fT hT hbT) ())
  (fS : PositiveRigidFiniteness (sourceGeometry G D))
  (hS : V3.CountParity (sourceGeometry G D) fS)
  (hbS : WeightedBoundary (sourceGeometry G D) fS (sourceCharacter G q βV βE))
  (P : DiscChoices (sourceGeometry G D))
  (fCO : IncidenceFinite (sourceGeometry G D) P (quantumIncidence pole))
  (hCOpar : CO.CountParity (sourceGeometry G D) P (quantumIncidence pole) fCO
    (sourceCharacter G q βV βE))
  (hCObdy : ClosedOpenBoundary (sourceGeometry G D) P (quantumIncidence pole) fCO
    (sourceCharacter G q βV βE) (sourceCategory G q βV βE D fS hS hbS) .torus)

local instance smithGroundModule
    (N : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) : Module K N :=
  Module.compHom N (algebraMap K (EquatorJacobian.Completion (criticalRoots q)))

local instance smithGroundTower (N : ModuleCat (EquatorJacobian.Completion (criticalRoots q))) :
    IsScalarTower K (EquatorJacobian.Completion (criticalRoots q)) N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- AD09, adaptation: Smith C instantiated on the ACTUAL completed universal count and
ACTUAL restricted critical count of the SAME decorated chord datum, with fixed weights. -/
abbrev GraphSmithCTransfer :=
  SmithCTransfer
    (completedGraphCOZero G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy)
    (graphClosedOpen G q βV βE D fS hS hbS pole P fCO hCOpar hCObdy)

/-- AD08 / AD09, adaptation: the actual restricted CO is injective from normalization of
the actual completed count and the source's precisely stated Smith C transfer rule. -/
theorem graphClosedOpen_injective_of_smithC
    (hnorm : UniversalTorusNormalization G q βV βE D pole fT hT hbT
      PT fCOT hCOTpar hCOTbdy)
    (hsmith : GraphSmithCTransfer G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
      fS hS hbS P fCO hCOpar hCObdy) :
    Function.Injective (graphClosedOpen G q βV βE D fS hS hbS pole P fCO hCOpar hCObdy) :=
  injective_of_smithCTransfer _ _ hsmith
    (completedGraphCOZero_bijective_of_Koszul_normalization G q βV βE D pole
      fT hT hbT PT fCOT hCOTpar hCOTbdy hnorm).injective

end JainFirst.PaperFaithful.CO

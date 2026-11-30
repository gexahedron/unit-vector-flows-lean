module

public import JainFirst.PaperFaithful.CO2.QuantumSocle
public import JainFirst.PaperFaithful.CO.GraphMaps
public import JainFirst.CliffordClosedOpenCompletion
import all JainFirst.PaperFaithful.CO2.QuantumSocle
import all JainFirst.FloerCountData
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.CO.Counted
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.EquatorCompletion

/-! # A finite coefficient test for the actual completed closed–open map

The two count identities below concern the same chosen chord and the same marked
counts that define the map. Reducing a coefficient of a boundary suffices.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open JainFirst.EquatorJacobian JainFirst.CliffordClosedOpen
open scoped BigOperators Classical

namespace JainFirst.Unconditional.Final.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

section Algebra

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [∀ X Y, Fintype (D.Generators X Y)]

local instance algebraUniversalGenerators :
    ∀ X Y : Unit, Fintype ((CO.universalGeometry G D).Generators X Y) :=
  fun _ _ ↦ inferInstanceAs (Fintype (D.Generators none none))

variable (pole : Dart E → UnitSphere)
  (fT : PositiveRigidFiniteness (CO.universalGeometry G D))
  (hT : V3.CountParity (CO.universalGeometry G D) fT)
  (hbT : RingWeightedBoundary (CO.universalGeometry G D) fT (CO.universalWeight G q βV βE))
  (PT : CO.DiscChoices (CO.universalGeometry G D))
  (fCOT : CO.IncidenceFinite (CO.universalGeometry G D) PT (CO.quantumIncidence pole))
  (hCOTpar : CO.CountParity (CO.universalGeometry G D) PT (CO.quantumIncidence pole) fCOT
    (CO.universalWeight G q βV βE))
  (hCOTbdy : CO.ClosedOpenBoundary (CO.universalGeometry G D) PT (CO.quantumIncidence pole) fCOT
    (CO.universalWeight G q βV βE) (CO.universalCategory G q βV βE D fT hT hbT) ())

local notation "Rhat" => EquatorJacobian.Completion (criticalRoots q)
local notation "CT" => CO.universalCategory G q βV βE D fT hT hbT
local notation "qK" => (fun i ↦ (q i : K))

local instance algebraGroundModule (N : ModuleCat Rhat) : Module K N :=
  Module.compHom N (algebraMap K Rhat)

local instance algebraGroundTower (N : ModuleCat Rhat) : IsScalarTower K Rhat N :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The actual completed length-zero CO count of the universal torus, read on the polynomial
quantum presentation `QH((S²)^N)^tw = K[x_i]/(x_i² − q_i)` through the fixed incidence basis
`CO2.quantumPresentation` (products of point classes ↦ incidence cells). -/
@[expose] def presentedCompletedCO :
    SphereQuantumPresentation qK →ₗ[K] (CT).HomCohomology () () :=
  CO.completedGraphCOZero G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy ∘ₗ
    (CO2.quantumPresentation qK).toLinearMap

/-- Multiplicativity of the actual marked count on the quantum presentation (§3.2). -/
@[expose] def CompletedCOMultiplicative : Prop :=
  let Φ := presentedCompletedCO G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
  ∀ a b, Φ (a * b) = (CT).cohomologyComp () () () (Φ a) (Φ b)

/-- The unital form of algebra compatibility used by the v1 witness. -/
@[expose] def CompletedCOAlgebraCompatibility : Prop :=
  let Φ := presentedCompletedCO G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
  (∀ y, (CT).cohomologyComp () () () (Φ 1) y = y ∧ (CT).cohomologyComp () () () y (Φ 1) = y) ∧
    CompletedCOMultiplicative G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
local notation "Φ" => presentedCompletedCO G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
local notation "rawCO" => CO.completedGraphCOZero G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy
local notation "sQ" => CO2.quantumSocle qK (fun i => (criticalRoots q i : K))
local notation "J" => (laurentCriticalIdeal qK).map (algebraMap (Laurent (Dart E) K) Rhat)
local notation "tProd" => ∏ i, algebraMap (Laurent (Dart E) K) Rhat (criticalParameter (criticalRoots q) i)
local notation "cellCycle" => fun a => CO.nullaryCycle (CO.universalGeometry G D) PT
  (CO.quantumIncidence pole) a fCOT (CO.universalWeight G q βV βE) hCOTpar (CT) () hCOTbdy

/-- The actual marked-count representative of the translated product of point classes. -/
def markedSocleCycle : (CT).Cycles () () :=
  (CO2.quantumPresentation qK sQ).sum fun a c => algebraMap K Rhat c • cellCycle a

local notation "Chord" => (CO.universalGeometry G D).Generators () ()
local notation "stripD" => ((CT).m.differential () () : (Chord →₀ Rhat) →ₗ[Rhat] (Chord →₀ Rhat))

local notation "coeff" => fun g : Chord => (Finsupp.lapply g : (Chord →₀ Rhat) →ₗ[Rhat] Rhat)

local notation "cs" => markedSocleCycle G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy

theorem presentedCompletedCO_socle : Φ sQ = (CT).cohomologyClass () () cs := by
  change rawCO (CO2.quantumPresentation qK sQ) = _
  rw [CO.completedGraphCOZero, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, markedSocleCycle, map_sum, map_smul, CO.universalClosedOpenZero,
    CO.closedOpenZero, Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro a _
  rfl

omit [Fintype E] in
/-- The extended Jacobian ideal is generated by the squares of the completed parameters. -/
theorem completed_square_ideal : J = Ideal.span (Set.range fun i =>
    (algebraMap (Laurent (Dart E) K) Rhat (criticalParameter (criticalRoots q) i)) ^ 2) := by
  rw [laurentCriticalIdeal_eq_span_parameter_sq (criticalRoots q) (criticalRoots_sq q), Ideal.map_span,
    ← Set.range_comp]
  simp [Function.comp_def]

/-- The squarefree top coefficient survives reduction modulo the square ideal. -/
theorem completed_top_ne_zero : Ideal.Quotient.mk J tProd ≠ 0 :=
  CO2.completed_socle_ne_zero qK (criticalRoots q) (criticalRoots_sq q)

/-- Both geometric identities use one even native chord. Membership is tested on each
basis input of the strip differential, and the marked coefficient is tested on `cs`. -/
def SocleCountCertificate : Prop :=
  ∃ g : (CO.universalGeometry G D).Generators () (),
    (CO.universalGeometry G D).degree () () g = 0 ∧
    (∀ x, coeff g (stripD (Finsupp.single x 1)) ∈ J) ∧
    Ideal.Quotient.mk J (coeff g (cs).val) = Ideal.Quotient.mk J tProd

/-- A boundary has zero selected coefficient modulo `J`, while the marked cycle has
nonzero coefficient there. -/
theorem presentedCompletedCO_socle_ne_zero
    (h : SocleCountCertificate G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Φ sQ ≠ 0 := by
  obtain ⟨g, _, hrow, hmarked⟩ := h
  rw [presentedCompletedCO_socle]
  intro hzero
  have hb := ((CT).cohomologyClass_eq_iff () () cs 0).mp (hzero.trans (map_zero _).symm)
  obtain ⟨b, hb⟩ := hb
  have heq : stripD b = (cs).val := by simpa using hb
  apply completed_top_ne_zero q
  rw [← hmarked, Ideal.Quotient.eq_zero_iff_mem, ← heq]
  rw [← Finsupp.univ_sum_single (b : Chord →₀ Rhat), map_sum, map_sum]
  apply Ideal.sum_mem
  intro x _
  rw [← Finsupp.smul_single_one, map_smul, map_smul, smul_eq_mul]
  exact Ideal.mul_mem_left _ _ (hrow x)

/-- The completed map on the native incidence cells is injective under the two count
identities and product preservation. This is the input consumed by Smith transfer. -/
theorem completedGraphCOZero_injective_of_socle
    (hmul : CompletedCOMultiplicative G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy)
    (h : SocleCountCertificate G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy) :
    Function.Injective rawCO := by
  have hinj := (CO2.quantum_injective_iff_socle qK _ (criticalRoots_sq q) (Φ).toAddMonoidHom
    (fun a b ha => by change Φ (a * b) = 0; change Φ a = 0 at ha; rw [hmul, ha, map_zero]; rfl)).2
    (presentedCompletedCO_socle_ne_zero G q βV βE D pole fT hT hbT PT fCOT hCOTpar hCOTbdy h)
  intro a b hab
  obtain ⟨x, rfl⟩ := (CO2.quantumPresentation qK).surjective a
  obtain ⟨y, rfl⟩ := (CO2.quantumPresentation qK).surjective b
  exact congrArg (CO2.quantumPresentation qK) (@hinj x y hab)

end Algebra
end JainFirst.Unconditional.Final.Native

module

public import JainFirst.PaperFaithful.FinalPSS
public import JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.PaperFaithful.Pearl.Evaluation

/-!
# The local fields in the final three-class theorem

T01--T20 are separated into specified configuration data, construction acceptance
(finiteness and exhaustive compactification), and adaptations (index, support,
actual evaluation/marked cycles, classical incidence and fixed source PSS equations).
The old local-model field and its nonvanishing conclusion are proved outputs.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

/-- T03/T05/T06/T08--T11, AD03/AD04/LI02/LI04: all seven actual trine
adaptations, with class labels retained before weighting. Compactification and
finiteness are construction fields and therefore do not occur in this conjunction. -/
def FinalTriangleAdaptation (T : Pearl.TriangleData) (hf : T.family.FiniteFibres)
    (p : triangle) : Prop :=
  T.family.RigidIndex FloerCountData.trinePearlDegree
    trineRelativeMaslov.hom.toAddMonoidHom ∧
  T.family.PositiveClasses trineRelativeMaslov.hom.toAddMonoidHom ∧
  Pearl.TriangleNullaryComparison T.family p ∧
  Pearl.TriangleMarkedCycleComparison T.markedCycle p ∧
  Pearl.TriangleFirstIncidence T.family Pearl.triangleDegreeOne T.markedCycle ∧
  Pearl.TrineMorseParity T.family hf ∧
  Pearl.TrineCupAtZeroClass T.family hf (Pearl.trineCohomologyBasis (k := K))

/-- AD03/AD04: insert the separately constructed exhaustive compactification into
the exact old trine acceptance, without an operation-vanishing hypothesis. -/
theorem triangleAccepted_of_final (T : Pearl.TriangleData) (hf : T.family.FiniteFibres)
    (p : triangle) (hc : T.boundary.Accepted) (ha : FinalTriangleAdaptation T hf p) :
    Pearl.TriangleAccepted T hf p :=
  ⟨ha.1, hc, ha.2⟩

section Local

variable {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q)
  {Λ : Type} [AddCommMonoid Λ] (w : Λ →+ Additive Kˣ)
  {n m : ℕ} (qV : Fin n → Fin 3 → Kˣ)
  (hqV : ∀ v, ∑ i, ((qV v i : K)⁻¹) = 0) (qE : Fin m → Kˣ)

/-- T01/T07/T12/T15/T20, CE01/CE04/AD06: fixed local configurations, bases,
counted PSS presentations and separately specified source maps. The PSS presentations
have the SAME `C.homComplex` targets; no arbitrary target complex is substituted.
Arguments of proof type only allow these data to be formed after local complexes
exist. No theorem is a field of this structure. -/
structure FinalLocalData where
  /-- T01: the actual trine families. -/
  trines : Fin n → Pearl.TriangleData
  /-- T12: the actual antidiagonal families. -/
  edges : Fin m → Pearl.AntidiagonalData
  /-- T06: the fixed actual trine evaluation point. -/
  point : triangle
  /-- T15: pearl generators in the vertex presentation. -/
  GPV : ZMod 2 → Type
  /-- T15: chord generators in the vertex presentation. -/
  GFV : ZMod 2 → Type
  /-- T15: pearl generators in the edge presentation. -/
  GPE : ZMod 2 → Type
  /-- T15: chord generators in the edge presentation. -/
  GFE : ZMod 2 → Type
  /-- T15: actual finite enumerations, not assumed comparison equations. -/
  fPV : ∀ i, Fintype (GPV i)
  /-- T15: the vertex chord enumerations. -/
  fFV : ∀ i, Fintype (GFV i)
  /-- T15: the edge pearl enumerations. -/
  fPE : ∀ i, Fintype (GPE i)
  /-- T15: the edge chord enumerations. -/
  fFE : ∀ i, Fintype (GFE i)
  /-- T15/T20: counted vertex PSS into the specified global source self-complex. -/
  PV : ∀ (fv : ∀ v, (trines v).family.FiniteFibres)
      (hv : ∀ v, Pearl.TriangleAccepted (trines v) (fv v) point),
    Pearl.ComparisonData (Λ := Λ)
      (tensorSelfComplex n (fun v ↦ Pearl.triangleComplex (qV v) (hqV v)
        (trines v) (fv v) point (hv v))) (C.homComplex .vertex .vertex) GPV GFV
  /-- T15/T20: counted edge PSS into the specified global source self-complex. -/
  PE : ∀ (fe : ∀ e, (edges e).family.FiniteFibres)
      (he : ∀ e, Pearl.AntidiagonalAccepted (edges e)),
    Pearl.ComparisonData (Λ := Λ)
      (tensorSelfComplex m (fun e ↦ Pearl.antidiagonalComplex (qE e) (edges e)
        (fe e) (he e))) (C.homComplex .edge .edge) GPE GFE
  /-- S04/T15: the separately specified source capped vertex PSS maps. -/
  sourceV : ∀ (fv : ∀ v, (trines v).family.FiniteFibres)
      (hv : ∀ v, Pearl.TriangleAccepted (trines v) (fv v) point),
    FinalPSSData (tensorSelfComplex n (fun v ↦ Pearl.triangleComplex (qV v) (hqV v)
      (trines v) (fv v) point (hv v))) (C.homComplex .vertex .vertex)
  /-- S04/T15: the separately specified source capped edge PSS maps. -/
  sourceE : ∀ (fe : ∀ e, (edges e).family.FiniteFibres)
      (he : ∀ e, Pearl.AntidiagonalAccepted (edges e)),
    FinalPSSData (tensorSelfComplex m (fun e ↦ Pearl.antidiagonalComplex (qE e) (edges e)
      (fe e) (he e))) (C.homComplex .edge .edge)

variable (d : FinalLocalData (Λ := Λ) C qV hqV qE)

attribute [local instance] FinalLocalData.fPV FinalLocalData.fFV
  FinalLocalData.fPE FinalLocalData.fFE

/-- T02/T04/T12/T14/T16, CE04/CE05/CE06: actual finite local fibres,
exhaustive compactifications and finiteness of all four PSS count families in each
of the two specified presentations. No index or weighted comparison is assumed. -/
def FinalLocalConstructed : Prop :=
  ∃ (fv : ∀ v, (d.trines v).family.FiniteFibres)
    (fe : ∀ e, (d.edges e).family.FiniteFibres),
    (∀ v, (d.trines v).boundary.Accepted) ∧ (∀ e, (d.edges e).boundary.Accepted) ∧
    (∀ hv, (d.PV fv hv).FiniteFibres) ∧ ∀ he, (d.PE fe he).FiniteFibres

omit [AddCommMonoid Λ] in
/-- CE04: the finite trine configuration witnesses fixed by construction. -/
theorem finalLocalTrineFinite (hc : FinalLocalConstructed C qV hqV qE d) :
    ∀ v, (d.trines v).family.FiniteFibres := Classical.choose hc

omit [AddCommMonoid Λ] in
/-- CE04: the finite antidiagonal configuration witnesses fixed by construction. -/
theorem finalLocalEdgeFinite (hc : FinalLocalConstructed C qV hqV qE d) :
    ∀ e, (d.edges e).family.FiniteFibres := Classical.choose (Classical.choose_spec hc)

omit [AddCommMonoid Λ] in
/-- CE04--CE06: the exact remaining construction clauses of the selected local data. -/
theorem finalLocal_constructed (hc : FinalLocalConstructed C qV hqV qE d) :
    (∀ v, (d.trines v).boundary.Accepted) ∧ (∀ e, (d.edges e).boundary.Accepted) ∧
    (∀ hv, (d.PV (finalLocalTrineFinite C qV hqV qE d hc) hv).FiniteFibres) ∧
    ∀ he, (d.PE (finalLocalEdgeFinite C qV hqV qE d hc) he).FiniteFibres :=
  Classical.choose_spec (Classical.choose_spec hc)

variable (hc : FinalLocalConstructed C qV hqV qE d)

/-- LI06/S04: Zapolsky v2 Theorems 5.7/5.8, PDF pp.106--107, for the
fixed source maps of both selected presentations. Their native identifications
are in `FinalLocalAdaptation`, not in the source assertion. -/
def FinalLocalSourceAssertions : Prop :=
  (∀ hv, FinalPSSSourceAssertion _ _
    (d.sourceV (finalLocalTrineFinite C qV hqV qE d hc) hv)) ∧
  ∀ he, FinalPSSSourceAssertion _ _
    (d.sourceE (finalLocalEdgeFinite C qV hqV qE d hc) he)

/-- T03/T05/T06/T08--T11/T13/T17--T20, AD03--AD07: the precise local
adaptations and actual counted PSS/source identifications. Every generator family,
cap, character and target is fixed by construction before these equations. -/
def FinalLocalAdaptation : Prop :=
  (∀ v, FinalTriangleAdaptation (d.trines v)
    (finalLocalTrineFinite C qV hqV qE d hc v) d.point) ∧
  (∀ e, (d.edges e).family.RigidIndex FloerCountData.antidiagonalPearlDegree
    antidiagonalRelativeMaslov.hom.toAddMonoidHom) ∧
  (∀ hv, FinalPSSAdaptation _ _
    (d.sourceV (finalLocalTrineFinite C qV hqV qE d hc) hv)
    (d.PV (finalLocalTrineFinite C qV hqV qE d hc) hv)
    ((finalLocal_constructed C qV hqV qE d hc).2.2.1 hv)
    (FloerCountData.weightSpecialization w)) ∧
  ∀ he, FinalPSSAdaptation _ _
    (d.sourceE (finalLocalEdgeFinite C qV hqV qE d hc) he)
    (d.PE (finalLocalEdgeFinite C qV hqV qE d hc) he)
    ((finalLocal_constructed C qV hqV qE d hc).2.2.2 he)
    (FloerCountData.weightSpecialization w)

/-- AD03--AD07: construct the exact old local-model field from the separated
local configuration construction, cited source PSS identities and adaptation equations. -/
theorem countedLocalModels_of_final
    (hlit : FinalLocalSourceAssertions C qV hqV qE d hc)
    (ha : FinalLocalAdaptation C w qV hqV qE d hc) :
    Pearl.CountedLocalModels (GPV := d.GPV) (GFV := d.GFV)
      (GPE := d.GPE) (GFE := d.GFE) C w qV hqV qE := by
  let fv := finalLocalTrineFinite C qV hqV qE d hc
  let fe := finalLocalEdgeFinite C qV hqV qE d hc
  have hv : ∀ v, Pearl.TriangleAccepted (d.trines v) (fv v) d.point :=
    fun v ↦ triangleAccepted_of_final _ _ _
      ((finalLocal_constructed C qV hqV qE d hc).1 v) (ha.1 v)
  have he : ∀ e, Pearl.AntidiagonalAccepted (d.edges e) :=
    fun e ↦ ⟨ha.2.1 e, (finalLocal_constructed C qV hqV qE d hc).2.1 e⟩
  exact ⟨d.trines, fv, d.point, hv, d.edges, fe, he, d.PV fv hv, d.PE fe he,
    (finalLocal_constructed C qV hqV qE d hc).2.2.1 hv,
    (finalLocal_constructed C qV hqV qE d hc).2.2.2 he,
    comparisonBoundaryAcceptance_of_finalPSS _ _ _ _ _ _ (hlit.1 hv) (ha.2.2.1 hv),
    comparisonBoundaryAcceptance_of_finalPSS _ _ _ _ _ _ (hlit.2 he) (ha.2.2.2 he)⟩

end Local

end JainFirst.PaperFaithful

module

public import JainFirst.PaperFaithful.Pearl.Classical
public import JainFirst.PaperFaithful.Pearl.Evaluation
public import JainFirst.PaperFaithful.Pearl.CountedMaps
public import JainFirst.PaperFaithful.LocalModels
import all JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.PaperFaithful.Pearl.CountedMaps
import all JainFirst.PaperFaithful.LocalModels
import all JainFirst.GraphBranes

/-!
# Local pearl acceptance supplies the residual graph local-model field

All structures in this file contain data. All unproved assertions are separately
named propositions on that data. The trine conditions refer to the actual J0 disc
fibre, a two-marked evaluation cycle, individual rigid-solution indices, an exhaustive
one-dimensional compactification, and classical zero-class counts. The antidiagonal
uses the corresponding solution-index and compactification conditions.

The graph-local theorem constructs the local lifts, cohomology bases and degree-one
class, then obtains the two periodic comparisons from the counted PSS maps. It does
not assume `GraphLocalPearlModels`, `SourceSelfNonzero`, or either periodic comparison.
The same character specializes both comparison presentations. Realizing the presented
configuration families by the native pearl/PSS solutions and establishing their
acceptance conditions remain CE01/CE04/CE05/CE06/AD04/AD05/AD06.

Buhovsky Theorem 4 supplies a binary Leibniz identity, not the full all-arity curved
Stasheff identity of the old pearl interface. The latter is explicitly retained as the
class-preserving boundary-realization obligation on all the presented operations.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

/-- CE05/CE06, construction-existence. Interior and end data of a pearl compactification.
Only spaces, topologies and labels are fields. Acceptance is a separate proposition. -/
structure BoundaryData {I Λ : Type} (D : OperationFamily I Λ) where
  /-- The actual unbroken expected-dimension-one moduli in every integral class. -/
  interior : (n : ℕ) → (Fin n → I) → I → Λ → Type
  /-- The topology must be the topology of those unbroken geometric moduli. -/
  topology : ∀ n x z B, TopologicalSpace (interior n x z B)
  /-- The exhaustive end space of the same family. -/
  ends : (n : ℕ) → (Fin n → I) → I → Type
  /-- The total integral class of an end. -/
  relClass : ∀ n x z, ends n x z → Λ

namespace BoundaryData

variable {I Λ : Type} [AddCommMonoid Λ] [Fintype I]
  {D : OperationFamily I Λ} (B : BoundaryData D)

/-- CE05/CE06/AD04, adaptation. Each supplied interior compactifies with exactly these
ends and exhaustive class-preserving gluing identifies them with the broken pearls. -/
def Accepted : Prop :=
  letI := B.topology
  D.BoundaryRealization B.interior B.ends B.relClass

/-- AD04, adaptation. The actual compactification acceptance proves the count boundary
identity. The identity itself is not a field of `BoundaryData`. -/
theorem boundaryIdentity (hf : D.FiniteFibres) (h : B.Accepted) :
    (D.counts hf).BoundaryIdentity := by
  let := B.topology
  exact D.boundaryIdentity_of_boundaryRealization hf B.interior B.ends B.relClass h

end BoundaryData

/-- CE01/CE04, construction-existence. A local trine count presentation and its boundary
spaces. It contains no asserted pearl or Floer theorem. -/
structure TriangleData where
  /-- The complete class-labelled pearl configuration family. -/
  family : OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology
  /-- Interior and end spaces for its compactification problems. -/
  boundary : BoundaryData family
  /-- The mod-two two-marked evaluation pushforwards, still to be constructed natively. -/
  markedCycle : IntegralTrineRelativeSecondHomology → TrineModTwoH₁

/-- LI02, literature. A fixed degree-one generator, constructed from the checked RP3
cohomology, shared by every local trine in the graph. -/
def triangleDegreeOne : SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) 1 :=
  Classical.choose exists_trine_degreeOne_ne_zero

/-- LI02, literature. Nonvanishing of the fixed mod-two degree-one generator. -/
theorem triangleDegreeOne_ne_zero : triangleDegreeOne ≠ 0 :=
  Classical.choose_spec exists_trine_degreeOne_ne_zero

/-- LI02/LI04/AD04, adaptation. Precise acceptance for the presented trine configurations.
The source-realization work is still open: `family` and `markedCycle` must be the actual
geometric counts and pushforward. No weighted operation-vanishing statement occurs here. -/
def TriangleAccepted (T : TriangleData) (hf : T.family.FiniteFibres) (p : triangle) : Prop :=
  T.family.RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom ∧
    T.boundary.Accepted ∧
    T.family.PositiveClasses trineRelativeMaslov.hom.toAddMonoidHom ∧
    TriangleNullaryComparison T.family p ∧
    TriangleMarkedCycleComparison T.markedCycle p ∧
    TriangleFirstIncidence T.family triangleDegreeOne T.markedCycle ∧
    TrineMorseParity T.family hf ∧
    TrineCupAtZeroClass T.family hf (trineCohomologyBasis (k := K))

namespace TriangleData

variable (T : TriangleData) (hf : T.family.FiniteFibres) (p : triangle)
  (h : TriangleAccepted T hf p)

include h

/-- AD04, adaptation. Individual solution indices supply the existing trine index input. -/
theorem index : TrianglePearlIndex (T.family.counts hf) :=
  T.family.classIndex_of_rigidIndex hf _ _ h.1

/-- AD04, adaptation. Exhaustive classwise compactification supplies the trine boundary input. -/
theorem boundaryIdentity : TrianglePearlBoundary (T.family.counts hf) :=
  T.boundary.boundaryIdentity hf h.2.1

/-- AD04, adaptation. The actual evaluation-fibre realization supplies the curvature input. -/
theorem curvature : TrianglePearlCurvature (T.family.counts hf)
    (triangleEvaluationCount triangleProductStructure p) :=
  triangleCurvature_of_nullaryComparison T.family hf p h.2.2.2.1

/-- AD04, adaptation. The actual marked-cycle and incidence comparisons supply the first entry. -/
theorem firstDifferential : TrianglePearlFirstDifferential (T.family.counts hf)
    triangleDegreeOne (V2.triangleSweepClass triangleProductStructure p) :=
  triangleFirstDifferential_of_markedIncidence T.family hf p triangleDegreeOne T.markedCycle
    h.2.2.2.2.1 h.2.2.2.2.2.1

variable {q : Fin 3 → Kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))

/-- AD04, adaptation. Positive-class geometry and the zero-class Morse comparison give
precisely the classical Morse hypothesis of `LocalModels`. -/
theorem classicalMorse : TriangleClassicalMorse β (T.family.counts hf) :=
  triangleClassicalMorse_of_zeroClass β T.family hf h.2.2.1 h.2.2.2.2.2.2.1

/-- AD04, adaptation. The same support and zero-class comparison give the classical cup
hypothesis in the constructed singular-cohomology basis. -/
theorem classicalCup : TriangleClassicalCup β (T.family.counts hf)
    (trineCohomologyBasis (k := K)) :=
  triangleClassicalCup_of_zeroClass β T.family hf h.2.2.1
    (trineCohomologyBasis (k := K)) h.2.2.2.2.2.2.2

end TriangleData

/-- CE01/CE04, construction-existence. The antidiagonal count and boundary presentations.
Minimal Maslov number four and the two Morse degrees are already proved in the project. -/
structure AntidiagonalData where
  /-- The class-labelled configuration family on the two Morse generators. -/
  family : OperationFamily (Fin 2) AntidiagonalDiscClass
  /-- Its actual expected-dimension-one interiors and exhaustive end spaces. -/
  boundary : BoundaryData family

/-- AD04, adaptation. The solution-level index and exhaustive boundary acceptances for
an antidiagonal pearl presentation. No self-cohomology calculation is an assumption. -/
def AntidiagonalAccepted (T : AntidiagonalData) : Prop :=
  T.family.RigidIndex FloerCountData.antidiagonalPearlDegree
    antidiagonalRelativeMaslov.hom.toAddMonoidHom ∧ T.boundary.Accepted

namespace AntidiagonalData

variable (T : AntidiagonalData) (hf : T.family.FiniteFibres) (h : AntidiagonalAccepted T)

include h

/-- AD04, adaptation. The actual antidiagonal rigid indices imply its class-index input. -/
theorem index : AntidiagonalPearlIndex (T.family.counts hf) :=
  T.family.classIndex_of_rigidIndex hf _ _ h.1

/-- AD04, adaptation. Its exhaustive compactification supplies the structural boundary input. -/
theorem boundaryIdentity : AntidiagonalPearlBoundary (T.family.counts hf) :=
  T.boundary.boundaryIdentity hf h.2

end AntidiagonalData

/-- DS01/LI03, adaptation. Construct a local trine lift from the supplied sphere weights.
No additional local-system existence premise is needed. -/
def localTrineLift (q : Fin 3 → Kˣ) (hq : ∑ i, ((q i : K)⁻¹) = 0) :
    Lift trinePair (trineSphereBackground q) := by
  apply Classical.choice
  obtain ⟨_, _, β, _, _⟩ := exists_trineBackgroundBrane q hq
  exact ⟨β⟩

/-- AD04, adaptation. The periodic trine complex from the specified accepted count
presentation and the constructed lift. Its nonvanishing is derived below. -/
abbrev triangleComplex (q : Fin 3 → Kˣ) (hq : ∑ i, ((q i : K)⁻¹) = 0)
    (T : TriangleData) (hf : T.family.FiniteFibres) (p : triangle)
    (h : TriangleAccepted T hf p) : FloerTensor.PeriodicComplex K :=
  trinePearlComplex (localTrineLift q hq) hq (T.family.counts hf) (T.index hf p h)
    (T.boundaryIdentity hf p h) (triangleEvaluationCount triangleProductStructure p)
    (triangle_evaluationCounts_equal p) (T.curvature hf p h)

/-- AD04, adaptation. The antidiagonal periodic complex uses the actual equal-weight lift. -/
abbrev antidiagonalComplex (q : Kˣ) (T : AntidiagonalData) (hf : T.family.FiniteFibres)
    (h : AntidiagonalAccepted T) : FloerTensor.PeriodicComplex K :=
  antidiagonalPearlComplex (antidiagonalBackgroundBrane q) (T.family.counts hf)
    (T.index hf h) (T.boundaryIdentity hf h)

/-- DS03/AD04, adaptation. All lower trine acceptances imply the full weighted Laurent
operation vanishing, using the integrated algebra. No vanishing count is an input. -/
theorem triangle_operations_zero_of_accepted (q : Fin 3 → Kˣ)
    (hq : ∑ i, ((q i : K)⁻¹) = 0) (T : TriangleData) (hf : T.family.FiniteFibres)
    (p : triangle) (h : TriangleAccepted T hf p) :
    (∀ z, (trinePearlLaurentCounts (localTrineLift q hq) (T.family.counts hf)).singleCoeff
      ![] z = 0) ∧
      ∀ i z, (trinePearlLaurentCounts (localTrineLift q hq) (T.family.counts hf)).singleCoeff
        ![i] z = 0 :=
  triangle_pearl_operations_zero (localTrineLift q hq) hq (T.family.counts hf)
    (T.index hf p h) (T.boundaryIdentity hf p h) p (T.curvature hf p h)
    triangleDegreeOne triangleDegreeOne_ne_zero (T.firstDifferential hf p h)
    (T.classicalMorse hf p h _) (trineCohomologyBasis (k := K)) (T.classicalCup hf p h _)

/-- DS03/AD04, adaptation. The accepted trine presentation has nonzero even periodic
cohomology; this is proved from its configurations, incidence and classical comparisons. -/
theorem triangle_even_nonzero_of_accepted (q : Fin 3 → Kˣ)
    (hq : ∑ i, ((q i : K)⁻¹) = 0) (T : TriangleData) (hf : T.family.FiniteFibres)
    (p : triangle) (h : TriangleAccepted T hf p) :
    Nontrivial ((triangleComplex q hq T hf p h).homology 0) :=
  triangle_pearl_even_nonzero (localTrineLift q hq) hq (T.family.counts hf)
    (T.index hf p h) (T.boundaryIdentity hf p h) p (T.curvature hf p h)
    triangleDegreeOne triangleDegreeOne_ne_zero (T.firstDifferential hf p h)
    (T.classicalMorse hf p h _) (trineCohomologyBasis (k := K)) (T.classicalCup hf p h _)

/-- DS07/AD04, adaptation. The accepted antidiagonal presentation has nonzero even
cohomology by the integrated degree exclusion, without a self-Floer endpoint premise. -/
theorem antidiagonal_even_nonzero_of_accepted (q : Kˣ) (T : AntidiagonalData)
    (hf : T.family.FiniteFibres) (h : AntidiagonalAccepted T) :
    Nontrivial ((antidiagonalComplex q T hf h).homology 0) :=
  (antidiagonalPearl_selfFloer (antidiagonalBackgroundBrane q) (T.family.counts hf)
    (T.index hf h) (T.boundaryIdentity hf h)).2.2.2

section Assembly

variable {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q)
  {n m : ℕ} (qV : Fin n → Fin 3 → Kˣ)
  (hqV : ∀ v, ∑ i, ((qV v i : K)⁻¹) = 0) (qE : Fin m → Kˣ)
  (TV : Fin n → TriangleData) (fV : ∀ v, (TV v).family.FiniteFibres) (p : triangle)
  (hV : ∀ v, TriangleAccepted (TV v) (fV v) p)
  (TE : Fin m → AntidiagonalData) (fE : ∀ e, (TE e).family.FiniteFibres)
  (hE : ∀ e, AntidiagonalAccepted (TE e))
  {Λ : Type} [AddCommMonoid Λ] (w : Λ →+ Additive Kˣ)
  {GPV GFV GPE GFE : ZMod 2 → Type}
  [∀ i, Fintype (GPV i)] [∀ i, Fintype (GFV i)]
  [∀ i, Fintype (GPE i)] [∀ i, Fintype (GFE i)]
  (PV : ComparisonData (Λ := Λ)
    (tensorSelfComplex n (fun v ↦ triangleComplex (qV v) (hqV v) (TV v) (fV v) p (hV v)))
    (C.homComplex .vertex .vertex) GPV GFV)
  (PE : ComparisonData (Λ := Λ)
    (tensorSelfComplex m (fun e ↦ antidiagonalComplex (qE e) (TE e) (fE e) (hE e)))
    (C.homComplex .edge .edge) GPE GFE)
  (fPV : PV.FiniteFibres) (fPE : PE.FiniteFibres)
  (hPV : PV.BoundaryAcceptance fPV (FloerCountData.weightSpecialization w))
  (hPE : PE.BoundaryAcceptance fPE (FloerCountData.weightSpecialization w))

include hPV hPE

/-- DS07/AD04/AD05/AD06, adaptation. Lower configuration acceptances and the two counted
PSS acceptances construct `LocalPearlModels`. Both comparisons use the same character.
Identifying their families with native PSS and split/continuation moduli is still open. -/
theorem localPearlModels_of_countedPSS : LocalPearlModels C qV hqV qE := by
  refine ⟨fun v ↦ localTrineLift (qV v) (hqV v), fun v ↦ (TV v).family.counts (fV v),
    fun v ↦ (TV v).index (fV v) p (hV v),
    fun v ↦ (TV v).boundaryIdentity (fV v) p (hV v), p,
    fun v ↦ (TV v).curvature (fV v) p (hV v),
    triangleDegreeOne, triangleDegreeOne_ne_zero,
    fun v ↦ (TV v).firstDifferential (fV v) p (hV v),
    fun v ↦ (TV v).classicalMorse (fV v) p (hV v) _,
    trineCohomologyBasis (k := K), fun v ↦ (TV v).classicalCup (fV v) p (hV v) _,
    fun e ↦ antidiagonalBackgroundBrane (qE e), fun e ↦ (TE e).family.counts (fE e),
    fun e ↦ (TE e).index (fE e) (hE e),
    fun e ↦ (TE e).boundaryIdentity (fE e) (hE e), ?_, ?_⟩
  · exact periodicComparison_symm_of_countedAcceptance PV fPV _ hPV
  · exact periodicComparison_symm_of_countedAcceptance PE fPE _ hPE

/-- DS07/AD04/AD05/AD06, adaptation. The source self-groups follow from the same local
configuration and counted comparison acceptances. This theorem never assumes the
`ResidualGraphPremises` local-model field or the desired nonzero self-groups. -/
theorem sourceSelfNonzero_of_countedLocalPSS : V4.SourceSelfNonzero C :=
  sourceSelfNonzero_of_localPearlModels C qV hqV qE
    (localPearlModels_of_countedPSS C qV hqV qE TV fV p hV TE fE hE w PV PE fPV fPE hPV hPE)

end Assembly


section ConstructedModels

variable {Q : ParityLinearQuiver.{0, 0, 0} K V2.Label} (C : AInfinityCategory Q)
  {Λ : Type} [AddCommMonoid Λ] (w : Λ →+ Additive Kˣ)
  {GPV GFV GPE GFE : ZMod 2 → Type}
  [∀ i, Fintype (GPV i)] [∀ i, Fintype (GFV i)]
  [∀ i, Fintype (GPE i)] [∀ i, Fintype (GFE i)]

/-- CE01/CE04/CE05/CE06/AD04/AD05/AD06, construction-existence and adaptation.
Existence of finite local presentations with the displayed lower acceptances and counted
PSS maps. This open proposition contains neither `LocalPearlModels` nor either periodic
comparison nor a nonzero self-group. Native realization is required when discharging it. -/
def CountedLocalModels {n m : ℕ} (qV : Fin n → Fin 3 → Kˣ)
    (hqV : ∀ v, ∑ i, ((qV v i : K)⁻¹) = 0) (qE : Fin m → Kˣ) : Prop :=
  ∃ (TV : Fin n → TriangleData) (fV : ∀ v, (TV v).family.FiniteFibres) (p : triangle)
    (hV : ∀ v, TriangleAccepted (TV v) (fV v) p)
    (TE : Fin m → AntidiagonalData) (fE : ∀ e, (TE e).family.FiniteFibres)
    (hE : ∀ e, AntidiagonalAccepted (TE e))
    (PV : ComparisonData (Λ := Λ)
      (tensorSelfComplex n
        (fun v ↦ triangleComplex (qV v) (hqV v) (TV v) (fV v) p (hV v)))
      (C.homComplex .vertex .vertex) GPV GFV)
    (PE : ComparisonData (Λ := Λ)
      (tensorSelfComplex m
        (fun e ↦ antidiagonalComplex (qE e) (TE e) (fE e) (hE e)))
      (C.homComplex .edge .edge) GPE GFE)
    (fPV : PV.FiniteFibres) (fPE : PE.FiniteFibres),
      PV.BoundaryAcceptance fPV (FloerCountData.weightSpecialization w) ∧
        PE.BoundaryAcceptance fPE (FloerCountData.weightSpecialization w)

/-- DS07/AD04/AD05/AD06, adaptation. The explicit lower construction suffices for the
local-model field consumed by the existing reduction. Its existence is still open. -/
theorem localPearlModels_of_countedLocalModels {n m : ℕ} (qV : Fin n → Fin 3 → Kˣ)
    (hqV : ∀ v, ∑ i, ((qV v i : K)⁻¹) = 0) (qE : Fin m → Kˣ)
    (h : CountedLocalModels (GPV := GPV) (GFV := GFV) (GPE := GPE) (GFE := GFE)
      C w qV hqV qE) : LocalPearlModels C qV hqV qE := by
  obtain ⟨TV, fV, p, hV, TE, fE, hE, PV, PE, fPV, fPE, hPV, hPE⟩ := h
  exact localPearlModels_of_countedPSS C qV hqV qE TV fV p hV TE fE hE w
    PV PE fPV fPE hPV hPE

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (hc : G.Cubic) (q : Dart E → Kˣ)
  (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
    ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)

/-- DS07/AD04/AD05/AD06, adaptation. Exact graph specialization: the local weights and
number of factors are fixed by G and q, and the inverse-weight equation is already proved.
No `ResidualGraphPremises` field is an input of this theorem. -/
theorem graphLocalPearlModels_of_countedLocalModels
    (h : CountedLocalModels (GPV := GPV) (GFV := GFV) (GPE := GPE) (GFE := GFE)
      C w (vertexWeights G hc q) (vertexWeights_inverse_sum G hc q hq)
      (fun e : Fin (Fintype.card E) ↦ q ((Fintype.equivFin E).symm e, false))) :
    GraphLocalPearlModels G hc q hq C :=
  localPearlModels_of_countedLocalModels C w _ _ _ h

/-- DS07/AD04/AD05/AD06, adaptation. The exact graph local construction proves both
source self-groups nonzero through the already integrated local-model consumer. -/
theorem graphSourceSelfNonzero_of_countedLocalModels
    (h : CountedLocalModels (GPV := GPV) (GFV := GFV) (GPE := GPE) (GFE := GFE)
      C w (vertexWeights G hc q) (vertexWeights_inverse_sum G hc q hq)
      (fun e : Fin (Fintype.card E) ↦ q ((Fintype.equivFin E).symm e, false))) :
    V4.SourceSelfNonzero C :=
  sourceSelfNonzero_of_graphLocalPearlModels G hc q hq C
    (graphLocalPearlModels_of_countedLocalModels C w G hc q hq h)

end ConstructedModels

end JainFirst.PaperFaithful.Pearl

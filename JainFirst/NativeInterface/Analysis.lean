module

public import JainFirst.NativeInterface.Sobolev
public import JainFirst.NativeInterface.Coherence
public import JainFirst.PolygonFredholmCapping
public import JainFirst.Native.RegularityPolygons
public import JainFirst.StripGluingLocal

/-!
# Acceptance propositions for native linearization and regularity

These are targets, not assertions of the analytic theorems. The source contract separates
the native nonlinear-atlas realization from the operator results. A Fredholm result for
an arbitrary operator does not discharge the native-atlas card. Domain parameters and a
translation slice must be included before using an expected quotient dimension.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff ENNReal NNReal

namespace JainFirst.NativeInterface

variable {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fredholm and index target for the actual completed derivative, after any orbit slice.
The fixed-domain index is normalized separately by the cap construction. -/
def FredholmIndexAcceptance (D : B →L[ℝ] F) (fixedIndex : ℤ)
    (parameters : ℕ) : Prop := D.IsFredholm ∧ D.index = fixedIndex + parameters

/-- Uniform right inverses in the fixed norms on the declared gluing parameter set. -/
def UniformRightInverseAcceptance {P : Type} (A : P → B →L[ℝ] F) (U : Set P) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∃ Q : F →L[ℝ] B,
    (A p).comp Q = ContinuousLinearMap.id ℝ F ∧ ‖Q‖ ≤ C

/-- The actual nonlinear chart equation has one uniform quadratic remainder bound. -/
def QuadraticEstimateAcceptance {P : Type} (f : P → B → F)
    (A : P → B →L[ℝ] F) (U : Set P) (r : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ x ∈ Metric.closedBall (0 : B) r,
    ∀ y ∈ Metric.closedBall (0 : B) r,
      ‖f p x - f p y - A p (x - y)‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖

/-- The preglued native equation has exponentially small error in its actual target norm. -/
def PreglueErrorAcceptance (residual : ℝ → F) : Prop :=
  ∃ C δ R₀ : ℝ, 0 ≤ C ∧ 0 < δ ∧
    ∀ R, R₀ ≤ R → ‖residual R‖ ≤ C * Real.exp (-δ * R)

/-- Regularity of the actual component operator and its single nodal evaluation.
The kernel condition must not be replaced by ambient evaluation surjectivity. -/
def SingleEvaluationAcceptance {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : B →L[ℝ] F) (ev : B →L[ℝ] V) : Prop :=
  A.IsFredholm ∧ Surjective A ∧ ∀ v, ∃ x, A x = 0 ∧ ev x = v

/-- Exact reusable capping implication. Both geometric comparison premises remain open
until supplied for the frozen Sobolev completion and actual nonlinear derivative. -/
theorem fredholmIndex_of_capping {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {hp : 2 < p} {m : ℕ} (C : PolygonFredholm.CappingData hp m B F)
    (D : B →L[ℝ] F) (hC : C.CompactComparison) (hD : C.RealizesLinearization D) :
    FredholmIndexAcceptance D C.viterboIndex m := C.isFredholm_index D hC hD

section Countable

variable {ι : Type} [Countable ι] {E T : ι → Type} {P : Type}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, NormedAddCommGroup (T j)] [∀ j, NormedSpace ℝ (T j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Simultaneous regularity and negative-index emptiness in a single coherent Banach
parameter space. There is no lower bound on `dimension`. Native chart coverage and
realization of the coherent parameter space are separate acceptance propositions. -/
def AllIndexRegularityAcceptance (f : ∀ j, E j × P → T j)
    (U : ∀ j, Set (E j × P)) (dimension : ι → ℤ) : Prop :=
  (∀ᶠ a in residual P, (∀ j, IsRegularParameterOn (f j) (U j) 0 a) ∧
    ∀ j, dimension j < 0 →
      IsEmpty {x : E j // (x, a) ∈ U j ∧ f j (x, a) = 0}) ∧
  Dense {a : P | (∀ j, IsRegularParameterOn (f j) (U j) 0 a) ∧
    ∀ j, dimension j < 0 →
      IsEmpty {x : E j // (x, a) ∈ U j ∧ f j (x, a) = 0}}

/-- The native all-index engine discharges the chart-level acceptance statement from
exact smoothness, state Fredholm/index, and universal surjectivity premises. -/
theorem allIndexRegularity_of_universal
    [∀ j, CompleteSpace (E j)] [∀ j, SecondCountableTopology (E j)]
    [∀ j, CompleteSpace (T j)] [CompleteSpace P] [SecondCountableTopology P]
    (f : ∀ j, E j × P → T j) (U : ∀ j, Set (E j × P)) (dimension : ι → ℤ)
    (order : ι → ℕ∞ω)
    (hcont : ∀ j z, z ∈ U j → f j z = 0 → ContDiffAt ℝ (order j) (f j) z)
    (hFred : ∀ j z, z ∈ U j → f j z = 0 →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)).IsFredholm)
    (hindex : ∀ j z, z ∈ U j → f j z = 0 →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)).index = dimension j)
    (htotal : ∀ j z, z ∈ U j → f j z = 0 → Surjective (fderiv ℝ (f j) z))
    (horder : ∀ j, ((dimension j).toNat + 1 : ℕ) ≤ order j) :
    AllIndexRegularityAcceptance f U dimension :=
  Native.Regularity.allIndices_of_universal f U (fun _ ↦ 0) dimension order
    hcont hFred hindex htotal horder

end Countable

section CoherentFamily

variable {V H M O : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {ι : Type} [Countable ι] {E T : ι → Type} {P : Type}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, NormedAddCommGroup (T j)] [∀ j, NormedSpace ℝ (T j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The same parameter family is coherent and simultaneously regular in all indices.
Nonlinear equation realization and native chart coverage are additional explicit targets. -/
def CoherentRegularityAcceptance (data : P → Geometry (form := form) L)
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m))
    (J : O → SmoothAlmostComplexStructure I M) (pair : O → O → PairData (form := form))
    (f : ∀ j, E j × P → T j) (U : ∀ j, Set (E j × P)) (dimension : ι → ℤ) : Prop :=
  (∀ p, (data p).pairData = pair ∧ Coherent (data p) atlas J) ∧
    AllIndexRegularityAcceptance f U dimension

end CoherentFamily

section NativeCoverage

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- Native configurations, including actual end expansions and relative-class maps. -/
abbrev NativeConfigurations := D.Configurations X x z

/-- Coverage must concern all native solutions, rather than a selected counted subset.
The chart equations and their derivatives still require geometric realization. -/
def NativeChartCoverageAcceptance {ι : Type} {S T : ι → Type}
    [∀ j, Zero (T j)] (f : ∀ j, S j → T j) (U : ∀ j, Set (S j))
    (repr : (Σ j, {v : S j // v ∈ U j ∧ f j v = 0}) → NativeConfigurations D X x z) :
    Prop := Surjective repr

/-- The native regularity target includes every configuration and every negative index.
`A u` must be the derivative in completed map/domain/slice coordinates for that `u`. -/
def NativeRegularityAcceptance
    (S T : NativeConfigurations D X x z → Type)
    [∀ u, NormedAddCommGroup (S u)] [∀ u, NormedSpace ℝ (S u)]
    [∀ u, NormedAddCommGroup (T u)] [∀ u, NormedSpace ℝ (T u)]
    (A : ∀ u, S u →L[ℝ] T u) (expected : NativeConfigurations D X x z → ℤ) : Prop :=
  ∀ u, Function.Surjective (A u) ∧ (A u).IsFredholm ∧
    (A u).index = expected u ∧ 0 ≤ expected u

end NativeCoverage

end JainFirst.NativeInterface

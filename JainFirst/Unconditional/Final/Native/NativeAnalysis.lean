module

public import JainFirst.NativeInterface.V2.Analysis
public import JainFirst.NativeInterface.V2.Coherence
public import JainFirst.NativeInterface.V2.DiscEndpoints
public import JainFirst.NativeInterface.V2.Milestones
public import JainFirst.Floer.V2.Bubbling
public import JainFirst.Unconditional.Polygon.Chart.OrbitLaw
public import JainFirst.Unconditional.Polygon.Orbit.StripIsolation
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V2.Bubbling

/-!
# Gate 2: the native analytic package on one geometry (corrected final wrapper)

Field of the corrected wrapper `FinalNativeOrdinaryPearlWitnessConstruction` (see
`research/agents/final_wrapper/STATE.md`), stated for an arbitrary Floer geometry and installed on
`D`, `S`, `T` in `Final/Native/Witness.lean`. It replaces the defective
`V4.OperatorChart.Realizes` route by the native sliced charts of
`NativeInterface/V2/Analysis.lean` and `NativeInterface/V2/Strips.lean`.

Source statements: manuscript `gp2_2_s2_flows_paper/s2_flows_bridgeless_graphs.tex` §3.2
(lines 722–750, the regular data of the Fukaya category); Seidel, *Fukaya categories and
Picard–Lefschetz theory*, (8.15)–(8.18) (weighted Fredholm theory), (11.9), Lemmas 11.7, 11.11,
(12.2)–(12.3) (index by capping and gluing), Lemmas 9.2, 9.3, 9.5, §9k (consistent perturbations);
McDuff–Salamon Theorem C.1.10 (disc Riemann–Roch); Robbin–Salamon 2001 Theorems A–B.

* `NativePolygonCharts`: an explicit family of realized native polygon charts at exponent `4`
  covering every native stable polygon, with the end gaps of the actual chords.
* `RelativeIndexContract` (**NEW**): an integer index function of the end data and the relative
  class, realized as the fixed-domain Fredholm index of the SAME realized centre derivatives
  (polygons) and of realized full-state strip derivatives (strips), reducing mod two to the
  chord degrees, additive under positive breaking and shifted by `μ_a(β)` under a disc attachment.
* `NativeAnalysisAt`: pair regularity, pair parity, same-chart pair parity, unary strip
  realization, the polygon charts with the index contract, disc endpoint evaluation at every
  chord endpoint, and coherent all-index regularity of a perturbation family through the geometry.
* `polygonRegularityAcceptance_of_nativeAnalysisAt`: the analysis gives
  `NativeInterface.V2.PolygonRegularityAcceptance` at exponent `4` for every `n ≥ 2, X, x, z`.
* `unaryOrbitLaw_of_nativeAnalysisAt`, `stableOrbitLaw_of_nativeAnalysisAt`: the two orbit laws,
  hence (`Chart.directCountParities_of_orbitLaws`) the count parities.

This module defines Props and proves only the implications above; no analysis is performed.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Final.Native

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The fixed Sobolev exponent `4` of the native charts. -/
instance fourFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)
  (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ a, DiscClass (L a) → ℤ)
  (branes : O → BraneData I M) (hform : form.IsNondegenerate) (δ : ℝ)
  (flow : O → O → ℝ → M → M) (gap : ∀ a b, D.Generators a b → ℝ)

/-- The end gaps of a polygon, output first, read from the actual chord gaps (the convention of
`NativeInterface.V2.NativeCertificate.endGap` and of `CoherentRegularityAcceptance`). -/
def polygonEndGap {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : Fin (n + 1) → ℝ :=
  Fin.cases (gap _ _ z) (fun i ↦ gap _ _ (x i))

/-- A family of native polygon chart sets, one for every stable profile. -/
abbrev PolygonChartFamily :=
  ∀ (n : ℕ) (_hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Set (PolygonChart D X x z 4)

/-- **Realized polygon charts (Gate 2).** Every chart of the family is realized
(`PolygonChart.Realized`: literal weighted completions at exponent `4`, the actual CR section, its
true derivative, quotient-chart realization, regularity of the derivative and the realized
index/parity clause) with the actual chord end gaps, and the family covers every native stable
polygon. Source: Seidel (8.15)–(8.18), §9k; manuscript §3.2, lines 722–750. -/
def NativePolygonCharts (charts : PolygonChartFamily D) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    (∀ c ∈ charts n hn X x z, c.Realized D X x z hn branes δ (polygonEndGap D gap X x z)) ∧
      ∀ u : D.Moduli X x z, ∃ c ∈ charts n hn X x z, u ∈ c.quotientChart.target

/-- An integer index function of the end data and the relative class. -/
abbrev RelativeIndexFunction :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O), (∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)) →
    D.Generators (X 0) (X (Fin.last n)) → PolygonClass (TopCat.of M) L → ℤ

/-- **NEW: the relative integer index and its additivity (Gate 2, consumed by Gate 3).**
`ind n X x z B` is an integer attached to the ends and the relative class `B`, such that:

1. *(polygon realization)* at every zero of every chart of the accepted family, the fixed-domain
   Fredholm index of the realized centre derivative (the derivative restricted to map
   directions, as in `PolygonChart.Realized`) equals `ind` of the class of the represented native
   configuration;
2. *(strip realization)* at every strip (stationary or not) some realized full-state section chart
   (the chart shape of `PairIndexParityAcceptance`) has, at a smooth zero with the same map, a
   Fredholm full-state derivative of index `ind 1 ![a, b] input output` of the strip class
   `stripClassWithLabels`;
3. *(mod two)* at positive arity `ind` reduces to `Σ deg(inputs) − deg(output)`;
4. *(breaking)* at every positive broken building the index of the glued class is the sum of the
   indices of the two levels (Seidel (11.9), (12.3));
5. *(disc attachment)* attaching a disc class `β` on the label `a` shifts the index by `μ a β`
   (Seidel Lemma 11.7 / McDuff–Salamon C.1.10 for the capped loop; relative form, no global
   `2c₁ = 0`, which fails on `(S²)^N`).

Clauses 4–5 are the relative additivity used by the Gate 3 face list
(`research/agents/gate3/FACES.md`, P9: "dimension of the regular class-`B` moduli is an integer
function of `B` and the ends, additive under `positiveBrokenClass`, and changes by `μ_a(β)` under a
disc attachment of class `β`"). -/
@[no_expose] def RelativeIndexContract (charts : PolygonChartFamily D) (ind : RelativeIndexFunction D) : Prop :=
  (∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    ∀ c ∈ charts n hn X x z, ∀ b (hb : b ∈ c.region) (hz : c.sectionMap b = 0),
      ((fderiv ℝ c.sectionMap b).comp (ContinuousLinearMap.inl ℝ
        (PolygonW1p c.normData c.reference c.planes 4) (Fin (n - 2) → ℝ))).index =
        ind n X x z (D.configurationClass X x z (c.represent ⟨b, hb, hz⟩))) ∧
  (∀ (a b : O) (input output : D.Generators a b) (u : Strip input output),
    ∃ c : StripSectionChart (D.pairData a b) input output 4 δ,
      c.SectionRealized (D.pairData a b) input output (branes a) (branes b) ∧
      ∃ w ∈ c.core, c.map w = u.map ∧ c.sectionMap w = 0 ∧
        (fderiv ℝ c.sectionMap w).IsFredholm ∧ (fderiv ℝ c.sectionMap w).index =
          ind 1 ![a, b] (unaryInputs D a b input) output (stripClassWithLabels D a b u)) ∧
  (∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : PolygonClass (TopCat.of M) L),
    ((ind n X x z B : ℤ) : ZMod 2) = (∑ i, D.degree _ _ (x i)) - D.degree _ _ z) ∧
  (∀ (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (p : Floer.V2.PositiveBroken D X x z),
    ind n X x z (Floer.V2.positiveBrokenClass D X x z p) =
      ind _ (p.1.innerPath X) (p.1.innerTuple X x) p.2.1 (D.moduliClass _ _ _ (Subtype.val p.2.2.1.val)) +
        ind _ (p.1.outerPath X) (p.1.replaceTuple X x p.2.1) (p.1.outerOutput X z)
          (D.moduliClass _ _ _ (Subtype.val p.2.2.2.val))) ∧
  ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : PolygonClass (TopCat.of M) L)
    (a : O) (β : DiscClass (L a)),
    ind n X x z (B + PolygonClass.disc (X := TopCat.of M) L a β) = ind n X x z B + μ a β

/-- **Gate 2 on one geometry.** One coherent admissible choice (branes, weight `δ`, flows, chord
gaps) at exponent `4`:

* `PairRegularityAcceptance` and `PairIndexParityAcceptance` for every ordered pair of labels;
* `Orbit.PairRegularParity` (regularity and parity on the SAME strip chart at every isolated strip
  orbit; consumed by the unary orbit law);
* `UnaryStripRealization` (unary polygon moduli are the strip moduli, with classes);
* an explicit realized covering polygon chart family and the relative index contract on it;
* `DiscEndpointAcceptance` at both endpoints of every chord (the stationary-bubble faces);
* `CoherentRegularityAcceptance` of a smooth perturbation family whose chosen member is this
  geometry, with these pairs and gaps.

Brane validity and support are not repeated: they are conjuncts of `PairRegularityAcceptance` at
the pair `(a, a)`. -/
def NativeAnalysisAt : Prop :=
  (∀ a b, PairRegularityAcceptance (D.pairData a b) hform (branes a) (branes b) 4 δ
    (flow a b) (gap a b)) ∧
  (∀ a b, PairIndexParityAcceptance (D.pairData a b) (branes a) (branes b) 4 δ (D.degree a b)) ∧
  (∀ a b, Unconditional.Polygon.Orbit.PairRegularParity (D.pairData a b) (L₀ := L a) (L₁ := L b)
    (branes a) (branes b) 4 δ (D.degree a b)) ∧
  (∀ a b, UnaryStripRealization D a b) ∧
  (∃ (charts : PolygonChartFamily D) (ind : RelativeIndexFunction D),
    NativePolygonCharts D branes δ gap charts ∧ RelativeIndexContract D μ branes δ charts ind) ∧
  (∀ (a b : O) (z : D.Generators a b),
    DiscEndpointAcceptance (branes a) (J a) (μ a) ⟨z.val chordStart, z.property.1⟩ 4 ∧
    DiscEndpointAcceptance (branes b) (J b) (μ b) ⟨z.val chordFinish, z.property.2.1⟩ 4) ∧
  ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P)
    (data : P → Geometry (form := form) L) (chosen : P)
    (actualGap : ∀ q a b, (data q).Generators a b → ℝ)
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m))
    (transition : ∀ q b n m, SewingPatch O q b n m → SewingPatch O q b n m →
      SewingParameters q b → SewingParameters q b),
    data chosen = D ∧
      CoherentRegularityAcceptance data chosen hform branes 4 δ flow D.pairData gap actualGap
        atlas transition J

variable {D J μ branes hform δ flow gap}

/-- The pair acceptance makes every polygon end gap admissible. -/
theorem admissibleWeight_polygonEndGap
    (hpair : ∀ a b, PairRegularityAcceptance (D.pairData a b) hform (branes a) (branes b) 4 δ
      (flow a b) (gap a b)) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (i : Fin (n + 1)) :
    AdmissibleWeight δ (polygonEndGap D gap X x z i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact ((hpair _ _).2.2.2.2.2.2.2.1 z).1
  · exact ((hpair _ _).2.2.2.2.2.2.2.1 (x j)).1

/-- **`PolygonRegularityAcceptance` at exponent `4` is literally implied** by the realized
covering chart family and the pair acceptance (admissible exponent, weight, gaps). -/
theorem polygonRegularityAcceptance_of_charts
    (hpair : ∀ a b, PairRegularityAcceptance (D.pairData a b) hform (branes a) (branes b) 4 δ
      (flow a b) (gap a b))
    {charts : PolygonChartFamily D} (hcharts : NativePolygonCharts D branes δ gap charts)
    (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    PolygonRegularityAcceptance D X x z 4 hn branes δ (polygonEndGap D gap X x z) := by
  obtain ⟨hp, hδ, -⟩ := hpair (X 0) (X 0)
  exact ⟨hp, hδ, admissibleWeight_polygonEndGap hpair X x z,
    charts n hn X x z, (hcharts n hn X x z).1, (hcharts n hn X x z).2⟩

/-- `PolygonRegularityAcceptance` at exponent `4`, universally over `n ≥ 2, X, x, z`. -/
theorem polygonRegularityAcceptance_of_nativeAnalysisAt
    (h : NativeAnalysisAt D J μ branes hform δ flow gap)
    (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) :
    PolygonRegularityAcceptance D X x z 4 hn branes δ (polygonEndGap D gap X x z) := by
  obtain ⟨hpair, -, -, -, ⟨charts, -, hcharts, -⟩, -⟩ := h
  exact polygonRegularityAcceptance_of_charts hpair hcharts n hn X x z

/-- The unary orbit law from same-chart pair parity and the unary strip realization. -/
theorem unaryOrbitLaw_of_nativeAnalysisAt [CompleteSpace E] (h : NativeAnalysisAt D J μ branes hform δ flow gap) :
    Unconditional.Polygon.Chart.UnaryOrbitLaw D := by
  obtain ⟨-, -, hpar, hreal, -⟩ := h
  exact Unconditional.Polygon.Orbit.unaryOrbitLaw_of_pairRegularParity D hreal
    (fun a b ↦ ⟨branes a, branes b, 4, inferInstance, δ, hpar a b⟩)

/-- The stable orbit law from the realized covering polygon charts. -/
theorem stableOrbitLaw_of_nativeAnalysisAt [CompleteSpace E]
    (h : NativeAnalysisAt D J μ branes hform δ flow gap) :
    Unconditional.Polygon.Chart.StableOrbitLaw D :=
  Unconditional.Polygon.Chart.stableOrbitLaw_of_polygonRegularityAcceptance D
    (fun n hn X x z ↦ ⟨4, inferInstance, branes, δ, polygonEndGap D gap X x z,
      polygonRegularityAcceptance_of_nativeAnalysisAt h (n + 2) hn X x z⟩)

/-- The count parity of the positive counts from the native analysis. -/
theorem countParity_of_nativeAnalysisAt [CompleteSpace E]
    (h : NativeAnalysisAt D J μ branes hform δ flow gap) (fR : V3.PositiveRigidFiniteness D) :
    V3.CountParity D fR :=
  Unconditional.Polygon.Chart.countParity_of_orbitLaws D fR
    (unaryOrbitLaw_of_nativeAnalysisAt h) (stableOrbitLaw_of_nativeAnalysisAt h)

end JainFirst.Unconditional.Final.Native

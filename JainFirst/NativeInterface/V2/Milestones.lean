module

public import JainFirst.NativeInterface.V2.Coherence
public import JainFirst.NativeInterface.V2.Application
public import JainFirst.NativeInterface.V2.Weights
public import JainFirst.NativeInterface.V2.Annulus
public import JainFirst.NativeInterface.V2.Incidence
public import JainFirst.NativeInterface.V2.DiscEndpoints
public import JainFirst.NativeInterface.V2.Gluing
public import JainFirst.Native.SliceCornerChords
public import JainFirst.Floer.V2.StripBubbleIdentity

/-!
# Three acceptance milestones

These are propositions to prove, not conditional analytic theorems. A proof must provide
all realizations and all native count identities. V1 has no corresponding milestone
statements. `NativeAcceptance` gathers the repaired ordinary-domain obligations; it does
not claim their existence. The vertex-block predicate is restricted to the actual
ordered pair; its pair data and unary polygon/strip identification are literal.

Zero-dimensional external operator models are not arguments of these milestones: their
chart models are the actual completions. Empty sewing collections fail the coverage
conjunct when a stable tree exists. Arbitrary convergence fails the full-carrier identity.
An empty native fibre is legitimate; therefore unconditional nonemptiness/rejection
lemmas for every chart or boundary fibre would be false. The annulus one-node surrogate
is separately rejected by `not_coupledAnnularBoundary_one_node`.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Filter Function MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JainFirst.NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  (μ : ∀ a, Floer.DiscClass (L a) → ℤ)

/-- Coordinate data of a proposed certificate. No field asserts an analytic theorem. -/
structure NativeCertificate (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- Actual brane presentations. -/
  branes : O → BraneData I M
  /-- One weight, fixed before accepting solutions. -/
  weight : ℝ
  /-- The actual Hamiltonian flows. -/
  flow : O → O → ℝ → M → M
  /-- Realized end gaps for the actual chord operators. -/
  gap : ∀ a b, D.Generators a b → ℝ
  /-- Actual plumbing patches. -/
  atlas : ∀ q b n m, Set (SewingPatch O q b n m)
  /-- Actual coordinate changes, including partial corners. -/
  transition : ∀ q b n m, SewingPatch O q b n m → SewingPatch O q b n m →
    SewingParameters q b → SewingParameters q b
  /-- Identification of the retained compactification with full buildings. -/
  full : ∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : RelativeClass L),
    Floer.V2.StableCompactification D J μ X x z B → FullBuilding D J

/-- The actual end gaps, with the output first. -/
def NativeCertificate.endGap {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : NativeCertificate D J μ p) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : Fin (n + 1) → ℝ :=
  Fin.cases (c.gap _ _ z) (fun i ↦ c.gap _ _ (x i))

/-- A canonical native simplex parameter on an interval. -/
def simplexTime : C(StdSimplex ℝ (Fin 2), Floer.ChordInterval) :=
  ⟨fun q ↦ ⟨q.weights 1, q.weights_nonneg 1, q.weights_apply_le_one 1⟩,
    (StdSimplex.continuous_weights_apply ℝ 1).subtype_mk _⟩

/-- Global labelled class of a strip, using its actual two triangles and labelled sides. -/
@[no_expose] def stripClassWithLabels (a b : O) {input output : D.Generators a b}
    (u : Strip input output) : RelativeClass L :=
  let lower : C(StdSimplex ℝ (Fin 2), L a) :=
    ⟨fun q ↦ ⟨u.map (simplexTime q, Floer.chordStart), u.atLower _⟩,
      (u.map.continuous.comp (simplexTime.continuous.prodMk continuous_const)).subtype_mk _⟩
  let upper : C(StdSimplex ℝ (Fin 2), L b) :=
    ⟨fun q ↦ ⟨u.map (simplexTime q, Floer.chordFinish), u.atUpper _⟩,
      (u.map.continuous.comp (simplexTime.continuous.prodMk continuous_const)).subtype_mk _⟩
  JainFirst.PolygonClass.ofChains (X := TopCat.of M) L
    (Floer.simplexChain (u.map.comp Floer.lowerTriangle) -
      Floer.simplexChain (u.map.comp Floer.upperTriangle))
    ((JainFirst.PolygonClass.side (X := TopCat.of M) L a 1).hom (Floer.simplexChain lower) -
      (JainFirst.PolygonClass.side (X := TopCat.of M) L b 1).hom (Floer.simplexChain upper))

/-- Unary polygon counts are the actual strip counts, preserving maps, energy, classes
and the native quotient topology, rather than merely the cardinality of a chosen set. -/
def UnaryStripRealization (a b : O) : Prop :=
  ∀ input output : D.Generators a b,
    letI : TopologicalSpace (D.Moduli ![a, b] (unaryInputs D a b input) output) :=
      nativeModuliTopology D ![a, b] (unaryInputs D a b input) output
    ∃ e : D.Moduli ![a, b] (unaryInputs D a b input) output ≃ₜ StripModuli input output,
      ∀ u : D.Configurations ![a, b] (unaryInputs D a b input) output,
        ∃ v : {v : Strip input output // v.Nonstationary},
          e (moduliPoint D ![a, b] (unaryInputs D a b input) output u) =
            stripPoint (D.pairData a b) input output v ∧
          u.val.2.solution.energy = v.val.energy ∧
          D.configurationClass ![a, b] (unaryInputs D a b input) output u =
            stripClassWithLabels D a b v.val ∧
          ∃ φ : u.val.1.surface ≃ₜ Floer.closedStrip,
            (∀ w : u.val.1.surface, u.val.2.solution.toFun w = Floer.stripMap v.val.map (φ w))

/-- All ordinary-domain analytic obligations, with no arbitrary section/operator models.
Pair regularity is selected before polygon data, stationary strips are separate,
and all-index regularity concerns only perturbed main components. -/
def NativeAcceptance {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hform : form.IsNondegenerate) (c : NativeCertificate D J μ p) : Prop :=
  AdmissibleExponent p ∧ 0 < c.weight ∧
  (∀ a b, PairRegularityAcceptance (D.pairData a b) hform (c.branes a) (c.branes b)
    p c.weight (c.flow a b) (c.gap a b) ∧
    PairIndexParityAcceptance (D.pairData a b) (c.branes a) (c.branes b)
      p c.weight (D.degree a b)) ∧
    (∀ a b, UnaryStripRealization D a b) ∧
    Coherent D c.atlas c.transition J ∧
    (∀ n (hn : 2 ≤ n) (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      PolygonRegularityAcceptance D X x z p hn c.branes c.weight (c.endGap D J μ X x z) ∧
      ∀ d : Domain n, PolygonDecayAcceptance (D.polygonData n X d)
        (L ∘ Floer.FloerGeometry.sideLabels X) (D.endPaths X x z) c.weight
        (c.endGap D J μ X x z)) ∧
    (∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      StableExtractionAcceptance D J X x z ∧ FiniteRealizedClassesAcceptance D X x z) ∧
    CompactificationAcceptance D J μ c.full ∧
    ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : RelativeClass L)
      (f : {e : CodimensionOneFaces D J μ X x z // Floer.V2.stableEndClass D J μ X x z e = B}),
      NativeEndGluingAcceptance D J X x z B c.branes p c.weight (c.gap _ _ z)
        (c.full n X x z B (compactificationFace D J μ X x z B f))

end JainFirst.NativeInterface.V2

namespace JainFirst.NativeInterface.V2

open CategoryTheory Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L)
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Floer.Kˣ)) (TopCat.of M)}
  (β : ∀ a, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L a))
    (ModuleCat.of ℤ (Additive Floer.Kˣ)) χ)

/-- The actual unary coefficient, without assuming finiteness in other arities. -/
@[no_expose] def nativeUnaryCoefficient (a b : O) (input output : D.Generators a b)
    [Finite (D.Rigid ![a, b] (unaryInputs D a b input) output)] : Floer.K :=
  letI := Fintype.ofFinite (D.Rigid ![a, b] (unaryInputs D a b input) output)
  ∑ u : D.Rigid ![a, b] (unaryInputs D a b input) output,
    (twistedWeight L β (D.moduliClass _ _ _ (rigidPoint D _ _ _ u)) : Floer.K)

/-- The actual nullary coefficient, using the same native classes and common lift. -/
@[no_expose] def nativeCurvatureCoefficient (a : O) (output : D.Generators a a)
    [Finite (D.Rigid ![a] (fun i : Fin 0 ↦ Fin.elim0 i) output)] : Floer.K :=
  letI := Fintype.ofFinite (D.Rigid ![a] (fun i : Fin 0 ↦ Fin.elim0 i) output)
  ∑ u : D.Rigid ![a] (fun i : Fin 0 ↦ Fin.elim0 i) output,
    (twistedWeight L β (D.moduliClass _ _ _ (rigidPoint D _ _ _ u)) : Floer.K)

/-- The zero potential summand also has zero actual native curvature coefficients.
Vanishing of geometric disc potentials alone does not identify these nullary counts.
No external count set or operator is supplied to this predicate. -/
def NativeCurvatureZeroAcceptance : Prop :=
  ∃ finiteCurvature : ∀ a (output : D.Generators a a),
    Finite (D.Rigid ![a] (fun i : Fin 0 ↦ Fin.elim0 i) output),
    letI := finiteCurvature
    ∀ a (output : D.Generators a a), nativeCurvatureCoefficient D β a output = 0

/-- The native unary operation, constructed from precisely those weighted coefficients. -/
def nativeUnaryDifferential (a b : O) [Fintype (D.Generators a b)]
    [∀ input output : D.Generators a b,
      Finite (D.Rigid ![a, b] (unaryInputs D a b input) output)] :
    Module.End Floer.K (D.Generators a b →₀ Floer.K) :=
  Finsupp.linearCombination Floer.K (fun input ↦
    ∑ output : D.Generators a b,
      Finsupp.single output (nativeUnaryCoefficient D β a b input output))

/-- The exponent instance is derived from the explicitly accepted finite exponent. -/
theorem exponentFact {p : ℝ≥0∞} (h : AdmissibleExponent p) : Fact (1 ≤ p) :=
  ⟨(by norm_num : (1 : ℝ≥0∞) ≤ 2).trans h.1.le⟩

/-- Actual vertex-block labels: lower tilted Clifford torus and upper ordered trine. -/
def vertexBlockLabels (t : ℝ) : Bool → Set (Fin 3 → UnitSphere) :=
  fun b ↦ if b then trine else TiltedTorus.vertexTorus t

/-- The repaired smooth-flow predicate is inhabited by the actual vertex-block data. -/
theorem vertexBlock_identityFlow :
    HamiltonianFlow Native.Slice.Block.stripData (fun _ x ↦ x) :=
  hamiltonianFlow_zero _ Native.Slice.Block.stripData_hamiltonian

/-- Actual finite chords in the vertex block are already proved, without an analytic premise. -/
theorem vertexBlock_finiteChords {t : ℝ} (ht : t ≠ 0) (hsmall : t ^ 2 < 3) :
    Finite (Native.Slice.Block.Chord t) := Native.Slice.Block.finite_chord ht hsmall

/-- Thin vertex-block strip milestone. A proof supplies actual regular pair data,
all chord strips including stationary ones, endpoint disc regularity, cross-class
extraction/finiteness, exhaustive two-fibre boundary, multiplicity-one collars, exact
unary polygon/strip identification, and the actual weighted curved-square identity.
There are no open analytic premises outside this proposition. -/
def VertexBlockStripSliceAcceptance (t : ℝ)
    (χ : CohomologyTwo (ModuleCat.of ℤ (Additive Floer.Kˣ))
      (TopCat.of (Fin 3 → UnitSphere)))
    (β : ∀ a, BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexBlockLabels t a))
      (ModuleCat.of ℤ (Additive Floer.Kˣ)) χ) : Prop :=
  t ≠ 0 ∧ t ^ 2 < 3 ∧
  ∃ (D : Geometry (form := Floer.sphereProductForm (Fin 3)) (vertexBlockLabels t))
    (J : Bool → SmoothAlmostComplexStructure (Floer.sphereProductModel (Fin 3))
      (Fin 3 → UnitSphere))
    (μ : ∀ a, Floer.DiscClass (vertexBlockLabels t a) →+ ℤ)
    (branes : Bool → BraneData (Floer.sphereProductModel (Fin 3)) (Fin 3 → UnitSphere))
    (p : ℝ≥0∞) (hp : AdmissibleExponent p),
    letI := exponentFact hp
    ∃ (δ : ℝ) (flow : ℝ → (Fin 3 → UnitSphere) → (Fin 3 → UnitSphere))
      (gap : D.Generators false true → ℝ),
      D.pairData false true = Native.Slice.Block.stripData ∧
      MatchesEnds D ∧ ZeroBoundaryForm D ∧ BoundaryStructures D J ∧
      MaslovRealization (vertexBlockLabels t) branes J μ ∧
      PairRegularityAcceptance (D.pairData false true)
        (Floer.sphereProductForm_isSymplectic (Fin 3)).isNondegenerate
        (branes false) (branes true) p δ flow gap ∧ UnaryStripRealization D false true ∧
      (∀ input output : D.Generators false true,
        DiscEndpointAcceptance (branes false) (J false) (μ false)
          ⟨output.val Floer.chordStart, output.property.1⟩ p ∧
        DiscEndpointAcceptance (branes true) (J true) (μ true)
          ⟨output.val Floer.chordFinish, output.property.2.1⟩ p ∧
        StableExtractionAcceptance D J ![false, true] (unaryInputs D false true input) output ∧
        FiniteRealizedClassesAcceptance D ![false, true] (unaryInputs D false true input) output ∧
        ∃ full : ∀ B : RelativeClass (vertexBlockLabels t),
          Floer.V2.StableCompactification D J (fun a ↦ μ a) ![false, true]
            (unaryInputs D false true input) output B → FullBuilding D J,
          CompactificationFibreAcceptance D J (fun a ↦ μ a) ![false, true]
            (unaryInputs D false true input) output full ∧
          ∀ B (face : {e : CodimensionOneFaces D J (fun a ↦ μ a) ![false, true]
            (unaryInputs D false true input) output //
              Floer.V2.stableEndClass D J (fun a ↦ μ a) ![false, true]
                (unaryInputs D false true input) output e = B}),
            NativeEndGluingAcceptance D J ![false, true] (unaryInputs D false true input)
              output B branes p δ (min (gap input) (gap output))
                (full B (compactificationFace D J (fun a ↦ μ a) ![false, true]
                  (unaryInputs D false true input) output B face))) ∧
      ∃ (finiteChords : Fintype (D.Generators false true))
        (finiteStrips : ∀ input output : D.Generators false true,
          Finite (D.Rigid ![false, true] (unaryInputs D false true input) output))
        (finiteLower : ∀ x : D.Generators false true, Finite
          (Floer.MaslovTwoEvaluationFiber (J false) (μ false)
            ⟨x.val Floer.chordStart, x.property.1⟩))
        (finiteUpper : ∀ x : D.Generators false true, Finite
          (Floer.MaslovTwoEvaluationFiber (J true) (μ true)
            ⟨x.val Floer.chordFinish, x.property.2.1⟩)) (W₀ W₁ : Floer.K),
        (letI := finiteLower
          ∀ x : D.Generators false true, Floer.discPotential (J false) (β false) (μ false)
            ⟨x.val Floer.chordStart, x.property.1⟩ = W₀) ∧
        (letI := finiteUpper
          ∀ x : D.Generators false true, Floer.discPotential (J true) (β true) (μ true)
            ⟨x.val Floer.chordFinish, x.property.2.1⟩ = W₁) ∧
        (letI := finiteChords
         letI := finiteStrips
         ∀ a : D.Generators false true →₀ Floer.K,
           nativeUnaryDifferential D β false true (nativeUnaryDifferential D β false true a) =
             (W₀ - W₁) • a)

/-- Actual binary coefficient, evaluated only after finiteness of its native carrier. -/
@[no_expose] def nativeBinaryCoefficient (a b c : O)
    (x : D.Generators a b) (y : D.Generators b c) (z : D.Generators a c)
    [Finite (D.Rigid ![a, b, c] (binaryInputs D a b c x y) z)] : Floer.K :=
  letI := Fintype.ofFinite (D.Rigid ![a, b, c] (binaryInputs D a b c x y) z)
  ∑ u : D.Rigid ![a, b, c] (binaryInputs D a b c x y) z,
    (twistedWeight L β (D.moduliClass _ _ _ (rigidPoint D _ _ _ u)) : Floer.K)

/-- Actual binary product of finite cochains with the common native weights. -/
def nativeBinaryProduct (a b c : O) [Fintype (D.Generators a c)]
    [∀ (x : D.Generators a b) (y : D.Generators b c) (z : D.Generators a c),
      Finite (D.Rigid ![a, b, c] (binaryInputs D a b c x y) z)]
    (u : D.Generators a b →₀ Floer.K) (v : D.Generators b c →₀ Floer.K) :
    D.Generators a c →₀ Floer.K :=
  u.sum fun x r ↦ v.sum fun y s ↦ ∑ z : D.Generators a c,
    Finsupp.single z (r * s * nativeBinaryCoefficient D β a b c x y z)

end JainFirst.NativeInterface.V2

namespace JainFirst.NativeInterface.V2

open CategoryTheory Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

variable {N : ℕ} {O : Type} [Countable O]
  {L : O → Set (Fin N → UnitSphere)}
  (D : Geometry (form := Floer.sphereProductForm (Fin N)) L)
  (J : O → SmoothAlmostComplexStructure (Floer.sphereProductModel (Fin N))
    (Fin N → UnitSphere))
  (μ : ∀ a, Floer.DiscClass (L a) →+ ℤ)
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Floer.Kˣ))
    (TopCat.of (Fin N → UnitSphere))}
  (β : ∀ a, BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Fin N → UnitSphere)) (L a))
    (ModuleCat.of ℤ (Additive Floer.Kˣ)) χ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (c : NativeCertificate D J (fun a ↦ μ a) p)

/-- The single application package also requires actual chord-normalization transport
and geometric potential invariance for the supplied comparison lift and gauge. Class
identification for every smoothing is already part of native gluing acceptance. The
comparison data are explicit; no claim is made for a different local system on a brane. -/
def ApplicationAcceptance
    (β' : ∀ a, BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of (Fin N → UnitSphere)) (L a))
      (ModuleCat.of ℤ (Additive Floer.Kˣ)) χ)
    (g : ∀ a b, D.Generators a b → Floer.Kˣ) : Prop :=
  NativeAcceptance D J (fun a ↦ μ a)
    (Floer.sphereProductForm_isSymplectic (Fin N)).isNondegenerate c ∧
    ApplicationConventions L D c.branes J μ β ∧
    NativeCurvatureZeroAcceptance D β ∧
    AllNormalizationTransportAcceptance D β ∧
    ChordGaugeTransportAcceptance D β β' g ∧
    ∃ (finiteLower : ∀ a b (x : D.Generators a b), Finite
      (Floer.MaslovTwoEvaluationFiber (J a) (μ a) ⟨x.val Floer.chordStart, x.property.1⟩))
      (finiteUpper : ∀ a b (x : D.Generators a b), Finite
      (Floer.MaslovTwoEvaluationFiber (J b) (μ b) ⟨x.val Floer.chordFinish, x.property.2.1⟩)),
      (letI := finiteLower
        ∀ a b (x : D.Generators a b), Floer.discPotential (J a) (β a) (μ a)
          ⟨x.val Floer.chordStart, x.property.1⟩ =
          Floer.discPotential (J a) (β' a) (μ a) ⟨x.val Floer.chordStart, x.property.1⟩) ∧
      (letI := finiteUpper
        ∀ a b (x : D.Generators a b), Floer.discPotential (J b) (β b) (μ b)
          ⟨x.val Floer.chordFinish, x.property.2.1⟩ =
          Floer.discPotential (J b) (β' b) (μ b) ⟨x.val Floer.chordFinish, x.property.2.1⟩)

/-- The one application package specialized to the paper's exact vertex, edge and
Clifford supports and prescribed dart background. The compact smooth embeddings and
support identifications are proved in `Application`; all remaining analytic and
geometric conventions are obligations of this Prop, rather than theorem fields. -/
def GraphApplicationAcceptance {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (q : Dart E → Floer.Kˣ)
    (D : Geometry (form := Floer.sphereProductForm (Fin (Fintype.card (Dart E))))
      (graphLabelsOnFin G))
    (J : Floer.V2.Label → SmoothAlmostComplexStructure
      (Floer.sphereProductModel (Fin (Fintype.card (Dart E))))
      (Fin (Fintype.card (Dart E)) → UnitSphere))
    (μ : ∀ a, Floer.DiscClass (graphLabelsOnFin G a) →+ ℤ)
    (β β' : ∀ a, BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of (Fin (Fintype.card (Dart E)) → UnitSphere))
        (graphLabelsOnFin G a)) (ModuleCat.of ℤ (Additive Floer.Kˣ))
      (Floer.twistingClass (fun i ↦ q ((Fintype.equivFin (Dart E)).symm i))))
    (c : NativeCertificate D J (fun a ↦ μ a) p)
    (g : ∀ a b, D.Generators a b → Floer.Kˣ) : Prop :=
  c.branes = graphBranesOnFin G φ ∧ ApplicationAcceptance D J μ β c β' g

/-- Stabilized unit and both unit homotopies, including every analytic obligation.
The unit domain has dimension `0-2+2=0`; its homotopy domain has dimension
`1-2+1=0` plus its actual interval parameter. Coverage uses the entire native zero
set and full graph boundary. The displayed identities use precisely those weighted
counts, not independently supplied algebraic operations. Pearl--chord PSS is a separate
comparison obligation, even after this milestone has been proved. -/
def MarkedPolygonUnitSliceAcceptance (U : UnitSliceData D)
    (β' : ∀ a, BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of (Fin N → UnitSphere)) (L a))
      (ModuleCat.of ℤ (Additive Floer.Kˣ)) χ)
    (g : ∀ a b, D.Generators a b → Floer.Kˣ) : Prop :=
  ApplicationAcceptance D J μ β c β' g ∧
    (∀ a output, (U.unitCount a output).Accepted D c.branes c.gap p c.weight 0 ∧
      (∀ t : UnitParameters,
        ((U.unitCount a output).problem t).kind = .markedDisc ∧
        DomainRealization (form := Floer.sphereProductForm (Fin N))
          ((U.unitCount a output).problem t) (U.unitDomain a output) 2 ∧
        (U.unitDomain a output).base.angle 0 = 0 ∧
        (U.unitDomain a output).interiorMark 0 = 0 ∧
        List.ofFn (((U.unitCount a output).problem t).ends) = [output.val] ∧
        (∀ i, ((U.unitCount a output).problem t).lowerLabel i = a ∧
          ((U.unitCount a output).problem t).upperLabel i = a) ∧
        ((U.unitCount a output).problem t).constraintCount = 0) ∧
      UnitCycleBoundaryAcceptance D U J a output p c.weight) ∧
    (∀ side a b input output,
      (U.homotopyCount side a b input output).Accepted D c.branes c.gap p c.weight 1 ∧
      (∀ t : UnitHomotopyParameters,
        ((U.homotopyCount side a b input output).problem t).kind = .markedDisc ∧
        DomainRealization (form := Floer.sphereProductForm (Fin N))
          ((U.homotopyCount side a b input output).problem t)
          (U.homotopyDomain side a b input output t) 2 ∧
        (U.homotopyDomain side a b input output t).base.angle 0 = 0 ∧
        (U.homotopyDomain side a b input output t).base.angle (Fin.last 1) =
          (if side then 4 else 2) * Real.pi / 3 ∧
        (U.homotopyDomain side a b input output t).boundaryMark 0 =
          Complex.exp (((if side then 2 else 4) * Real.pi / 3 : ℝ) * Complex.I) ∧
        (U.homotopyDomain side a b input output t).boundaryMark 0 ∈
          ((U.homotopyCount side a b input output).problem t).side (if side then a else b) ∧
        List.ofFn (((U.homotopyCount side a b input output).problem t).ends) =
          [output.val, input.val] ∧
        (∀ i, ((U.homotopyCount side a b input output).problem t).lowerLabel i = a ∧
          ((U.homotopyCount side a b input output).problem t).upperLabel i = b) ∧
        ((U.homotopyCount side a b input output).problem t).constraintCount = 0) ∧
      UnitHomotopyBoundaryAcceptance D U J side a b input output p c.weight) ∧
    ∃ (finiteChords : ∀ a b, Fintype (D.Generators a b))
      (finiteNative : ∀ n (X : Fin (n + 1) → O)
        (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
        (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z))
      (finiteUnits : ∀ a output, Finite (U.unitCount a output).Rigid)
      (finiteHomotopies : ∀ side a b input output,
        Finite (U.homotopyCount side a b input output).Rigid),
      letI := finiteChords
      letI := finiteNative
      letI := finiteUnits
      letI := finiteHomotopies
      (∀ a output, U.unitCochain a output = (U.unitCount a output).count β) ∧
      (∀ side a b input output,
        U.homotopy side a b (Finsupp.single input 1) output =
          (U.homotopyCount side a b input output).count β) ∧
      (∀ a,
        letI : ∀ input output : D.Generators a a,
            Finite (D.Rigid ![a, a] (unaryInputs D a a input) output) :=
          fun input output ↦ finiteNative 1 ![a, a] (unaryInputs D a a input) output
        nativeUnaryDifferential D β a a (U.unitCochain a) = 0) ∧
      ∀ a b (x : D.Generators a b →₀ Floer.K),
        letI : ∀ input output : D.Generators a b,
            Finite (D.Rigid ![a, b] (unaryInputs D a b input) output) :=
          fun input output ↦ finiteNative 1 ![a, b] (unaryInputs D a b input) output
        letI : ∀ (u : D.Generators a a) (v : D.Generators a b) (z : D.Generators a b),
            Finite (D.Rigid ![a, a, b] (binaryInputs D a a b u v) z) :=
          fun u v z ↦ finiteNative 2 ![a, a, b] (binaryInputs D a a b u v) z
        letI : ∀ (u : D.Generators a b) (v : D.Generators b b) (z : D.Generators a b),
            Finite (D.Rigid ![a, b, b] (binaryInputs D a b b u v) z) :=
          fun u v z ↦ finiteNative 2 ![a, b, b] (binaryInputs D a b b u v) z
        nativeBinaryProduct D β a a b (U.unitCochain a) x - x =
          nativeUnaryDifferential D β a b (U.homotopy true a b x) +
            U.homotopy true a b (nativeUnaryDifferential D β a b x) ∧
        nativeBinaryProduct D β a b b x (U.unitCochain b) - x =
          nativeUnaryDifferential D β a b (U.homotopy false a b x) +
            U.homotopy false a b (nativeUnaryDifferential D β a b x)

/-- Native annular homotopy on the cyclic-word source used in generation.
The reference `OC`, `COZero`, `coproduct` and `composition` are arguments, not new
existential operators. Their composite matrix elements must be the two actual nodal
boundary counts. The fixed CR derivative is the actual annular derivative: the index
formula in `IncidenceAnalyticAcceptance` has Euler characteristic zero, adds exactly
the modulus/angle parameters, and subtracts the actual evaluation equations. The full
carrier contains every bubble and both nodes; no exclusion is an external premise. -/
def AnnulusSliceAcceptance {Q Bar : Type}
    [AddCommGroup Q] [Module Floer.K Q] [AddCommGroup Bar] [Module Floer.K Bar]
    (a : O) (S : AnnulusSliceData D a)
    (OC : (AnnulusWord D →₀ Floer.K) →ₗ[Floer.K] Q)
    (COZero : Q →ₗ[Floer.K] (D.Generators a a →₀ Floer.K))
    (coproduct : (AnnulusWord D →₀ Floer.K) →ₗ[Floer.K] Bar)
    (composition : Bar →ₗ[Floer.K] (D.Generators a a →₀ Floer.K))
    (dSource : Module.End Floer.K (AnnulusWord D →₀ Floer.K))
    (β' : ∀ b, BackgroundBrane
      (TopPair.ofSubset (X := TopCat.of (Fin N → UnitSphere)) (L b))
      (ModuleCat.of ℤ (Additive Floer.Kˣ)) χ)
    (g : ∀ a b, D.Generators a b → Floer.Kˣ) : Prop :=
  ApplicationAcceptance D J μ β c β' g ∧
    (∀ w output, AnnulusDomainAcceptance D S w output ∧
      IncidenceAnalyticAcceptance (S.count w output).problem (S.count w output).classOf
        c.branes p c.weight (w.additional + 1) (S.equations w) (S.count w output).index ∧
      (∀ q, SurfaceClassRealization (form := Floer.sphereProductForm (Fin N))
        (L := L) ((S.count w output).problem q) ((S.count w output).classOf q) ∧
        SurfaceEndRealization D ((S.count w output).problem q)) ∧
      (S.count w output).EndGaps D c.gap c.weight) ∧
    ∃ (finiteChords : Fintype (D.Generators a a))
      (finiteStrips : ∀ input output : D.Generators a a,
        Finite (D.Rigid ![a, a] (unaryInputs D a a input) output))
      (finiteCounts : ∀ w output, Finite (S.count w output).Rigid),
      letI := finiteChords
      letI := finiteStrips
      letI := finiteCounts
      (∀ w output, S.homotopy (Finsupp.single w 1) output = (S.count w output).count β) ∧
      (∀ w output,
        ∃ (B : CountBoundaryData D J (Icc (0 : ℝ) 1 × (Fin w.additional → ℝ))
          (S.count w output) 0) (finiteBoundary : Finite (B.Boundary D J)),
          letI := finiteBoundary
          AnnulusBoundaryAcceptance D J S w output p c.weight B ∧
          B.faceCount D J β (AnnulusInteriorFace D J B.problem B.classOf) =
            COZero (OC (Finsupp.single w 1)) output ∧
          B.faceCount D J β (AnnulusBoundaryFace D J B.problem B.classOf) =
            composition (coproduct (Finsupp.single w 1)) output ∧
          B.faceCount D J β (AnnulusBreakingFace D J B.problem B.classOf) =
            (nativeUnaryDifferential D β a a (S.homotopy (Finsupp.single w 1)) +
              S.homotopy (dSource (Finsupp.single w 1))) output ∧
          B.faceCount D J β (fun _ ↦ True) = 0) ∧
      COZero.comp OC - composition.comp coproduct =
        (nativeUnaryDifferential D β a a).comp S.homotopy + S.homotopy.comp dSource

end JainFirst.NativeInterface.V2

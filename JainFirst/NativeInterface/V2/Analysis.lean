module

public import JainFirst.NativeInterface.V2.Tube
public import JainFirst.NativeInterface.Analysis
public import JainFirst.Floer.PolygonResidualFrame
import all JainFirst.Floer.GeometricCounts

/-!
# V2 native equation, derivative, quotient and index realization

V1 map: `FredholmIndexAcceptance`, `NativeChartCoverageAcceptance`,
`NativeRegularityAcceptance`, `CoherentRegularityAcceptance` are superseded here and
in `V2.Coherence`. `UniformRightInverseAcceptance`, `QuadraticEstimateAcceptance`,
`PreglueErrorAcceptance`, `fredholmIndex_of_capping`, and the *chart-level*
`AllIndexRegularityAcceptance`, `allIndexRegularity_of_universal` are unchanged,
re-exported. `SingleEvaluationAcceptance` is replaced by endpoint incidence below.
`NativeConfigurations` is unchanged, re-exported. Chart-level results alone are never
milestone acceptance. Bubble components are not in the all-index perturbation scope.

A local zero-dimensional surrogate fails completion realization when the actual source
or target is nontrivial. Empty native moduli can legitimately have empty chart atlases;
thus unconditional rejection of every empty analytic atlas would be mathematically false.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- The canonical point of the actual native quotient. -/
@[no_expose] def moduliPoint (u : D.Configurations X x z) : D.Moduli X x z := by
  exact (Quotient.mk (D.configurationSetoid X x z) u)

/-- The actual CR residual, with values in the tangent fibre over the map. -/
def crResidual (d : Domain n) (u : ℂ → M) (w : ℂ) : TangentSpace I (u w) :=
  let Q := D.polygonData n X d
  Q.derivative u w Complex.I - Q.complexStructure w (u w) (Q.derivative u w 1)

/-- Actual angle topology on conformal domain data. -/
instance domainTopology (n : ℕ) : TopologicalSpace (Domain n) :=
  .induced (fun d ↦ d.angle) inferInstance

/-- Three fixed punctures remove the disc automorphisms; remaining parameters number
`n-2`. This normalization is only used for stable polygons `n ≥ 2`. -/
def NormalizedDomain (n : ℕ) : Set (Domain n) :=
  {d | d.angle 0 = 0 ∧ d.angle (Fin.last n) = 4 * Real.pi / 3 ∧
    ∀ i : Fin (n + 1), i.val = 1 → d.angle i = 2 * Real.pi / 3}

variable {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth-core agreement determines the completed CR section by continuity.
`map`, `domain` and the fibre frame are those used to represent the native solutions.
No derivative of an arbitrary nonsmooth Sobolev map is used: the equality is on `core`. -/
def SectionRealization (U core : Set B) (f : B → F)
    (domain : B → Domain n) (map : B → ℂ → M)
    (frame : ∀ b, BundleFrame (I := I) (map b))
    (S : SobolevData) (p : ℝ≥0∞) [Fact (1 ≤ p)] (target : F ≃L[ℝ] PolygonLp (V := E) S p) : Prop :=
  IsOpen U ∧ core ⊆ U ∧ U ⊆ closure core ∧ ContDiffOn ℝ ∞ f U ∧
    (∀ b ∈ core, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (map b) (domain b).surface) ∧
    ∀ b ∈ core, (target (f b) : ℂ → E) =ᵐ[S.measure]
      (fun w ↦ S.weight w • frame b w (crResidual D X (domain b) (map b) w))

/-- First variations in map directions are the actual jets in the declared completion.
The finite domain directions are retained by `source`, rather than added to an index. -/
def VariationRealization {d : Domain n} (S : SobolevData)
    (planes : Fin (n + 1) → ℂ → Submodule ℝ E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (source : B ≃L[ℝ] (PolygonW1p S d planes p × (Fin (n - 2) → ℝ)))
    (U core : Set B) (map : B → ℂ → M)
    (frame : ∀ b, BundleFrame (I := I) (map b)) : Prop :=
  ∀ b ∈ core ∩ U, ∀ (ξ : ℂ → E) (v : PolygonW1p S d planes p),
    ContDiffOn ℝ ∞ ξ d.surface →
    (v.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d ξ →
    ∀ w ∈ d.surface, HasMFDerivAt 𝓘(ℝ) I
      (fun t : ℝ ↦ map (b + t • source.symm (v, 0)) w) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame b w).symm (ξ w)))

/-- A native quotient chart has the topology and the actual representative map.
It covers an open neighbourhood, and not merely a selected counted set. -/
def QuotientChartRealization (f : B → F) (U : Set B)
    (repr : {b : B // b ∈ U ∧ f b = 0} → D.Configurations X x z)
    (chart : OpenPartialHomeomorph {b : B // f b = 0} (D.Moduli X x z)) : Prop :=
  chart.source = {b | b.val ∈ U} ∧
    (∀ b : {b : B // b ∈ U ∧ f b = 0},
      chart ⟨b.val, b.property.2⟩ = moduliPoint D X x z (repr b)) ∧
    (∀ u : D.Configurations X x z, moduliPoint D X x z u ∈ chart.target →
      ∃ b, moduliPoint D X x z (repr b) = moduliPoint D X x z u)

/-- Polygon index specification for the actual derivative after fixing three punctures.
The fixed index is the actual fixed-domain Fredholm index; its Maslov/capping
normalization must be proved by the supplied capping comparison, not chosen freely. -/
def PolygonIndexRealization {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (_hn : 2 ≤ n) (fixed : W →L[ℝ] F)
    (A : B →L[ℝ] F) (dimension : ℤ) : Prop :=
  fixed.IsFredholm ∧ A.IsFredholm ∧
    A.index = fixed.index + (n : ℤ) - 2 ∧ dimension = A.index

/-- Sliced nonstationary strip index, with an actual codimension-one orbit slice. -/
def StripIndexRealization {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (fixed : W →L[ℝ] F) (slice : W →L[ℝ] ℝ) (orbit : W)
    (e : B ≃L[ℝ] slice.ker) (A : B →L[ℝ] F) (dimension : ℤ) : Prop :=
  slice orbit = 1 ∧ fixed orbit = 0 ∧
    A = fixed.comp ((slice.ker.subtypeL).comp e.toContinuousLinearMap) ∧
    fixed.IsFredholm ∧ A.IsFredholm ∧ A.index = fixed.index - 1 ∧ dimension = A.index

/-- Stationary strips have their full state operator; no free translation is removed. -/
def StationaryOperatorRegularity {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : PairData (form := form)} {L₀ L₁ : Set M}
    (input output : Chord A L₀ L₁) (operator : Strip input output → W →L[ℝ] F) : Prop :=
  ∀ u : Strip input output, ¬ u.Nonstationary →
    (operator u).IsFredholm ∧ Surjective (operator u) ∧ (operator u).index = 0

/-- Regularity is accepted only for the derivative of the realized section.
The index and coverage realizations are additional conjuncts of the milestone Props. -/
def SectionDerivativeRegularity (f : B → F) (U : Set B) (A : B → B →L[ℝ] F) : Prop :=
  ∀ b ∈ U, f b = 0 → HasFDerivAt f (A b) b ∧
    (A b).IsFredholm ∧ Surjective (A b)

/-- Disc evaluation is required only at the finite chord-endpoint incidence locus.
`ev` is the derivative of the actual single evaluation in brane coordinates.
No global evaluation submersion and no multiply-covered regularity is requested. -/
def KernelEvaluationSurjectivity {W V : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : W →L[ℝ] F) (ev : W →L[ℝ] V) (atEndpoint : Prop) : Prop :=
  atEndpoint → A.IsFredholm ∧ Surjective A ∧ ∀ v, ∃ w, A w = 0 ∧ ev w = v

/-- A stationary translation vector cannot serve as the nonstationary slice direction. -/
theorem not_stripIndexRealization_zero_orbit {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (fixed : W →L[ℝ] F) (slice : W →L[ℝ] ℝ)
    (e : B ≃L[ℝ] slice.ker) (A : B →L[ℝ] F) (dimension : ℤ) :
    ¬ StripIndexRealization fixed slice 0 e A dimension := by
  intro h
  have hzero : (0 : ℝ) = 1 := by simpa using h.1
  exact zero_ne_one hzero

/-- The displayed polygon formula is a consequence of the accepted realized index. -/
theorem PolygonIndexRealization.dimension {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {hn : 2 ≤ n}
    {fixed : W →L[ℝ] F} {A : B →L[ℝ] F}
    {dimension : ℤ} (h : PolygonIndexRealization hn fixed A dimension) :
    dimension = fixed.index + (n : ℤ) - 2 := h.2.2.2.trans h.2.2.1

end JainFirst.NativeInterface.V2

namespace JainFirst.NativeInterface.V2

open Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- A chart's coordinate data. The source and target types are the literal native
weighted completions; they cannot be replaced by zero-dimensional spaces. -/
structure PolygonChart (p : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- Reference domain for the bundle and completion. -/
  reference : Domain n
  /-- Actual source frame, density and weight. -/
  normData : SobolevData
  /-- Boundary planes in the actual target bundle frame. -/
  planes : Fin (n + 1) → ℂ → Submodule ℝ E
  /-- The nonlinear coordinate equation. -/
  sectionMap : (PolygonW1p normData reference planes p × (Fin (n - 2) → ℝ)) →
    PolygonLp (V := E) normData p
  /-- Coordinate neighbourhood. -/
  region : Set (PolygonW1p normData reference planes p × (Fin (n - 2) → ℝ))
  /-- Dense smooth core in the coordinate neighbourhood. -/
  core : Set (PolygonW1p normData reference planes p × (Fin (n - 2) → ℝ))
  /-- Actual varying domain. -/
  domain : (Fin (n - 2) → ℝ) → Domain n
  /-- Coordinates on the normalized domain moduli, with their actual angle topology. -/
  domainChart : OpenPartialHomeomorph (Fin (n - 2) → ℝ) (NormalizedDomain n)
  /-- Actual source trivialization from the reference domain. -/
  transport : (Fin (n - 2) → ℝ) → ℂ → ℂ
  /-- Its actual inverse on each punctured closed surface. -/
  inverseTransport : (Fin (n - 2) → ℝ) → ℂ → ℂ
  /-- Actual off-shell maps. -/
  map : (PolygonW1p normData reference planes p × (Fin (n - 2) → ℝ)) → ℂ → M
  /-- Trivializations of the pullback tangent bundle along these maps. -/
  frame : ∀ b, BundleFrame (I := I) (fun w ↦ map b (transport b.2 w))
  /-- A zero represents an actual expanded native configuration. -/
  represent : {b // b ∈ region ∧ sectionMap b = 0} → D.Configurations X x z
  /-- Local zero set chart in the native quotient topology. -/
  quotientChart : OpenPartialHomeomorph {b // sectionMap b = 0} (D.Moduli X x z)

/-- The native weighted chart model including the `n-2` domain directions. -/
abbrev PolygonChart.Model {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : PolygonChart D X x z p) :=
  PolygonW1p c.normData c.reference c.planes p × (Fin (n - 2) → ℝ)

/-- All chart realizations, including representative equality and the true derivative.
The fixed-domain operator is obtained by restricting that same derivative to map directions. -/
def PolygonChart.Realized {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : PolygonChart D X x z p) (hn : 2 ≤ n)
    (branes : O → BraneData I M) (δ : ℝ) (gap : Fin (n + 1) → ℝ) : Prop :=
  (∀ a, (branes a).support = L a) ∧ AdmissibleExponent p ∧
    (∀ b ∈ c.core, SobolevRealization (D.polygonData n X c.reference) c.normData
      δ (gap 0) p (branes ∘ Floer.FloerGeometry.sideLabels X)
      (fun w ↦ c.map b (c.transport b.2 w)) (c.frame b) c.planes) ∧
    (IsOpen c.region ∧ c.core ⊆ c.region ∧ c.region ⊆ closure c.core ∧
      ContDiffOn ℝ ∞ c.sectionMap c.region ∧
      ∀ b ∈ c.core,
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (c.map b) (c.domain b.2).surface ∧
        (c.sectionMap b : ℂ → E) =ᵐ[c.normData.measure]
          (fun w ↦ c.normData.weight w • c.frame b w
            ((D.polygonData n X (c.domain b.2)).residualAlong (c.map b) (c.transport b.2 w)
              (fderivWithin ℝ (c.transport b.2) c.reference.surface w (c.normData.first w))))) ∧
    (∀ b ∈ c.region,
      Set.BijOn (c.transport b.2) c.reference.surface (c.domain b.2).surface ∧
      (∀ w ∈ c.reference.surface, c.inverseTransport b.2 (c.transport b.2 w) = w) ∧
      (∀ w ∈ (c.domain b.2).surface, c.transport b.2 (c.inverseTransport b.2 w) = w) ∧
      (∀ i w, w ∈ c.reference.side i → c.transport b.2 w ∈ (c.domain b.2).side i) ∧
      ContDiffOn ℝ ∞ (c.transport b.2) c.reference.surface ∧
      ContDiffOn ℝ ∞ (c.inverseTransport b.2) (c.domain b.2).surface) ∧
    (∀ b ∈ c.region, ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : Floer.ChordInterval),
      (if i = 0 then s ≤ -R else R ≤ s) →
      c.transport b.2 (((D.polygonData n X c.reference).endChart i).toFun (s, t)) =
        ((D.polygonData n X (c.domain b.2)).endChart i).toFun (s, t)) ∧
    TubularChartRealization (I := I) c.reference.surface c.normData.measure p
      (weightedJet c.normData c.reference)
      (ContinuousLinearMap.fst ℝ _ _) (PolygonW1p c.normData c.reference c.planes p).subtypeL
      Prod.snd c.region c.core (fun b w ↦ c.map b (c.transport b.2 w)) ∧
    VariationRealization c.normData c.planes p (ContinuousLinearEquiv.refl ℝ _)
      c.region c.core (fun b w ↦ c.map b (c.transport b.2 w)) c.frame ∧
    (∀ b ∈ c.region, b.2 ∈ c.domainChart.source ∧
      c.domain b.2 = (c.domainChart b.2).val) ∧
    (∀ i, ∃ (γ : ℝ → ℂ)
      (trace : PolygonW1p c.normData c.reference c.planes p →L[ℝ]
        Lp E p (volume.restrict (Ioo (0 : ℝ) 1))),
      TraceRealization c.normData c.planes p γ i trace) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun b : c.Model ↦ (c.domain b.2).angle i) c.region) ∧
    (∀ b : {b // b ∈ c.region ∧ c.sectionMap b = 0},
      (c.represent b).val.1 = c.domain b.val.2 ∧
      (c.represent b).val.2.solution.toFun = c.map b.val) ∧
    QuotientChartRealization D X x z c.sectionMap c.region c.represent c.quotientChart ∧
    SectionDerivativeRegularity c.sectionMap c.region (fderiv ℝ c.sectionMap) ∧
    ∀ b ∈ c.region, c.sectionMap b = 0 →
      let A := fderiv ℝ c.sectionMap b
      let fixed := A.comp (ContinuousLinearMap.inl ℝ
        (PolygonW1p c.normData c.reference c.planes p) (Fin (n - 2) → ℝ))
      PolygonIndexRealization hn fixed A A.index ∧
      (A.index : ZMod 2) =
        (∑ i, D.degree (X i.castSucc) (X i.succ) (x i)) -
          D.degree (X 0) (X (Fin.last n)) z + n

/-- Every native stable polygon is covered by a realized chart with the actual equation.
This is restricted to perturbed main components, not arbitrary sphere/disc covers. -/
def PolygonRegularityAcceptance (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (branes : O → BraneData I M) (δ : ℝ) (gap : Fin (n + 1) → ℝ) : Prop :=
  AdmissibleExponent p ∧ 0 < δ ∧ (∀ i, AdmissibleWeight δ (gap i)) ∧
  ∃ charts : Set (PolygonChart D X x z p),
    (∀ c ∈ charts, c.Realized D X x z hn branes δ gap) ∧
    ∀ u : D.Moduli X x z, ∃ c ∈ charts, u ∈ c.quotientChart.target

/-- Native regularity acceptance includes the full realized polygon chart collection;
no free section or substitute source/target space is an argument. -/
abbrev NativeRegularityAcceptance (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (branes : O → BraneData I M) (δ : ℝ) (gap : Fin (n + 1) → ℝ) : Prop :=
  PolygonRegularityAcceptance D X x z p hn branes δ gap

/-- Coverage acceptance is coverage by these same realized native completed charts. -/
abbrev NativeChartCoverageAcceptance (p : ℝ≥0∞) [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (branes : O → BraneData I M) (δ : ℝ) (gap : Fin (n + 1) → ℝ) : Prop :=
  PolygonRegularityAcceptance D X x z p hn branes δ gap

end JainFirst.NativeInterface.V2

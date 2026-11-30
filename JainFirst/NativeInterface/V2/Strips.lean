module

public import JainFirst.NativeInterface.V2.Analysis
public import JainFirst.NativeInterface.V2.Ends
import all JainFirst.Floer.Strip

/-!
# V2 native sliced strip charts and prior pair regularity

V1 map: `Strip`, `StripModuli` remain unchanged. The strip part of
`NativeRegularityAcceptance` is superseded by `PairRegularityAcceptance`. Stationary
strips are accepted separately with the unsliced operator. The source is the literal
closed-span completion of curved-boundary, two-ended growing weighted jets.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Two-ended weighted jets in the genuine strip coordinates. -/
def stripJet (δ : ℝ) (ξ : ℝ × ℝ → E) (z : ℝ × ℝ) : E × E × E :=
  Real.exp (δ * |z.1|) • (ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
    fderivWithin ℝ ξ Floer.closedStrip z (0, 1))

/-- Smooth compactly supported curved-boundary strip jets. -/
def stripCore (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) (p : ℝ≥0∞) :
    Set (Lp (E × E × E) p (volume.restrict Floer.openStrip)) :=
  {v | ∃ ξ : ℝ × ℝ → E, ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧
    HasCompactSupport ξ ∧ (∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s) ∧
    (v : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ}

/-- Actual two-ended strip completion in the fixed raw jet norm. -/
def StripW1p (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (E × E × E) p (volume.restrict Floer.openStrip)) :=
  (Submodule.span ℝ (stripCore δ planes p)).topologicalClosure

/-- Actual equation target in the same cylindrical coordinates. -/
abbrev StripLp (p : ℝ≥0∞) := Lp E p (volume.restrict Floer.openStrip)

variable (A : PairData (form := form)) {L₀ L₁ : Set M}
  (input output : Chord A L₀ L₁)

/-- Strip topology is fixed by its actual compactified map, before taking the quotient. -/
instance stripTopology : TopologicalSpace (Strip input output) :=
  .induced (fun u ↦ u.map) inferInstance

/-- The topology on the translation quotient is the native quotient topology. -/
@[no_expose] instance stripModuliTopology : TopologicalSpace (StripModuli input output) :=
  inferInstanceAs (TopologicalSpace (Quotient (Floer.stripTranslation input output)))

/-- Canonical native translation-quotient point. -/
@[no_expose] def stripPoint (u : {u : Strip input output // u.Nonstationary}) :
    StripModuli input output := Quotient.mk (Floer.stripTranslation input output) u

/-- Actual strip residual in the pullback tangent fibre. -/
def stripResidual (map : C(Floer.ChordInterval × Floer.ChordInterval, M)) (w : ℝ × ℝ) :
    TangentSpace I (Floer.stripMap map w) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) I (Floer.stripMap map) w (1, 0) +
    A.complexStructure.tangentEndomorphism (w.2, Floer.stripMap map w)
      (Floer.stripTimeDerivative A map w)

/-- Coordinates for the full map space and its equation. -/
structure StripSectionChart (_A : PairData (form := form)) {L₀ L₁ : Set M}
    (_input _output : Chord _A L₀ L₁) (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) where
  /-- Actual curved boundary planes in a bundle frame. -/
  planes : Bool → ℝ → Submodule ℝ E
  /-- Open full-state coordinate neighbourhood. -/
  region : Set (StripW1p δ planes p)
  /-- Dense smooth core. -/
  core : Set (StripW1p δ planes p)
  /-- Actual compactified maps. -/
  map : StripW1p δ planes p → C(Floer.ChordInterval × Floer.ChordInterval, M)
  /-- Frame at the actual value of every map. -/
  frame : ∀ b w, TangentSpace I (Floer.stripMap (map b) w) ≃L[ℝ] E
  /-- Completed CR section. -/
  sectionMap : StripW1p δ planes p → StripLp (E := E) p

/-- Full-state coordinates with a slice for the nonstationary translation quotient. -/
structure StripChart (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ)
    extends StripSectionChart A input output p δ where
  /-- Slice functional in the actual completion. -/
  slice : StripW1p δ planes p →L[ℝ] ℝ
  /-- Actual infinitesimal longitudinal translation at each zero of the section. -/
  orbit : {b : StripW1p δ planes p // b ∈ region ∧ sectionMap b = 0} →
    StripW1p δ planes p
  /-- Representation of sliced zeros by native nonstationary strips. -/
  represent : {b : slice.ker // b.val ∈ region ∧ sectionMap b.val = 0} →
    {u : Strip input output // u.Nonstationary}
  /-- Chart in the actual native translation quotient. -/
  quotientChart : OpenPartialHomeomorph
    {b : slice.ker // sectionMap b.val = 0} (StripModuli input output)

/-- Full-state equation and tangent realization, including curved trace and a genuine
weighted trace. The derivative cannot be replaced by an unrelated operator. -/
def StripSectionChart.SectionRealized {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
    (c : StripSectionChart A input output p δ) (lower upper : BraneData I M) : Prop :=
  lower.support = L₀ ∧ upper.support = L₁ ∧ AdmissibleExponent p ∧ 0 < δ ∧
    IsOpen c.region ∧ c.core ⊆ c.region ∧ c.region ⊆ closure c.core ∧
    ContDiffOn ℝ ∞ c.sectionMap c.region ∧
    (∃ complexJets : StripW1p δ c.planes p →L[ℝ]
        Lp (E × E × E) p ((volume : Measure ℂ).restrict
          {z | (z.re, z.im) ∈ Floer.openStrip}),
      (∀ v, (complexJets v : ℂ → E × E × E) =ᵐ[(volume : Measure ℂ).restrict
        {z | (z.re, z.im) ∈ Floer.openStrip}] (fun z ↦ v.val (z.re, z.im))) ∧
      TubularChartRealization (I := I) {z : ℂ | (z.re, z.im) ∈ Floer.closedStrip}
        ((volume : Measure ℂ).restrict {z | (z.re, z.im) ∈ Floer.openStrip}) p
        (fun ξ z ↦ stripJet δ (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I)) (z.re, z.im))
        (ContinuousLinearMap.id ℝ _) complexJets (fun _ ↦ (0 : Fin 0 → ℝ))
        c.region c.core (fun b z ↦ Floer.stripMap (c.map b) (z.re, z.im))) ∧
    (∀ b ∈ c.core, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
      (Floer.stripMap (c.map b)) Floer.closedStrip ∧
      (c.sectionMap b : ℝ × ℝ → E) =ᵐ[volume.restrict Floer.openStrip]
        (fun w ↦ Real.exp (δ * |w.1|) • c.frame b w (stripResidual A (c.map b) w))) ∧
    (∀ b ∈ c.core, ∀ s v,
      (c.frame b (s, 0) v ∈ c.planes false s ↔
        lower.TangentAt (Floer.stripMap (c.map b) (s, 0)) v)) ∧
    (∀ b ∈ c.core, ∀ s v,
      (c.frame b (s, 1) v ∈ c.planes true s ↔
        upper.TangentAt (Floer.stripMap (c.map b) (s, 1)) v)) ∧
    (∀ side : Bool, ∃ trace : StripW1p δ c.planes p →L[ℝ] Lp E p volume,
      ∀ (ξ : ℝ × ℝ → E) (v : StripW1p δ c.planes p),
        ContDiffOn ℝ ∞ ξ Floer.closedStrip →
        (v.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
        (trace v : ℝ → E) =ᵐ[volume] (fun s ↦ ξ (s, if side then 1 else 0))) ∧
    (∀ b ∈ c.core, ∀ (ξ : ℝ × ℝ → E) (v : StripW1p δ c.planes p),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip →
      (v.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      ∀ w ∈ Floer.closedStrip, HasMFDerivAt 𝓘(ℝ) I
        (fun t : ℝ ↦ Floer.stripMap (c.map (b + t • v)) w) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((c.frame b w).symm (ξ w)))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ b ∈ c.region, ∀ w ∈ Floer.closedStrip, ∀ v,
      ‖c.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I (Floer.stripMap (c.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (Floer.stripMap (c.map b) w) v‖ ≤ C * ‖c.frame b w v‖

/-- The full-state equation and tangent realization of a quotient chart. -/
abbrev StripChart.SectionRealized {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
    (c : StripChart A input output p δ) (lower upper : BraneData I M) : Prop :=
  c.toStripSectionChart.SectionRealized A input output lower upper

/-- Sliced zeros give the native quotient, with actual translation orbit and index. -/
def StripChart.Realized {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}
    (c : StripChart A input output p δ) (lower upper : BraneData I M) : Prop :=
  c.SectionRealized A input output lower upper ∧
    (∀ b : {b : c.slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0},
      (c.represent b).val.map = c.map b.val.val) ∧
    c.quotientChart.source = {b | b.val.val ∈ c.region} ∧
    (∀ b : {b : c.slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0},
      c.quotientChart ⟨b.val, b.property.2⟩ = stripPoint A input output (c.represent b)) ∧
    ∀ b (hb : b ∈ c.region) (hz : c.sectionMap b = 0),
      let fixed := fderiv ℝ c.sectionMap b
      let sliced := fixed.comp c.slice.ker.subtypeL
      let orbit := c.orbit ⟨b, hb, hz⟩
      (orbit.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip]
        stripJet δ (fun w ↦ c.frame b w
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Floer.stripMap (c.map b)) w (1, 0))) ∧
      c.slice orbit ≠ 0 ∧ HasFDerivAt c.sectionMap fixed b ∧ Surjective sliced ∧
      StripIndexRealization (B := c.slice.ker) (F := StripLp (E := E) p)
        fixed c.slice ((c.slice orbit)⁻¹ • orbit) (ContinuousLinearEquiv.refl ℝ _)
        sliced (fixed.index - 1)

/-- The end operator is straightened by the derivative of the actual Hamiltonian flow.
Its planes and complex structure are exactly the actual brane/chord data. -/
def EndSpectralRealization (lower upper : BraneData I M)
    (φ : ℝ → M → M) (chord : Chord A L₀ L₁) (gap : ℝ) : Prop :=
  (∀ t ∈ Icc (0 : ℝ) 1,
    chord.val (Floer.chordParameter t) = φ t (chord.val Floer.chordStart)) ∧
    ∃ (frame : ∀ t : ℝ, TangentSpace I (chord.val (Floer.chordParameter t)) ≃L[ℝ] E)
      (J₀ : ℝ → AlmostComplexStructure E) (F₀ F₁ : Submodule ℝ E),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v : TangentSpace I (chord.val Floer.chordStart),
        frame t ((tangentSpaceCast I (φ t (chord.val Floer.chordStart))
          (chord.val (Floer.chordParameter t)))
          (mfderiv I I (φ t) (chord.val Floer.chordStart) v)) =
          frame 0 ((tangentSpaceCast I (chord.val Floer.chordStart)
            (chord.val (Floer.chordParameter 0))) v)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v,
        J₀ t (frame t v) = frame t
          (A.complexStructure.tangentEndomorphism (t, chord.val (Floer.chordParameter t)) v)) ∧
      (∀ v, frame 0 v ∈ F₀ ↔
        lower.TangentAt (chord.val (Floer.chordParameter 0)) v) ∧
      (∀ v, frame 1 v ∈ F₁ ↔
        upper.TangentAt (chord.val (Floer.chordParameter 1)) v) ∧
      SpectralGapRealization (Floer.asymptoticOperator J₀ (fun _ ↦ 0)) F₀ F₁ gap

/-- Prior regular pair data include smooth nondegeneracy, all native nonstationary
strips, stationary strips, and a common admissible weight and actual end gaps.
The stationary operators below are derivatives of full-state sections at actual maps. -/
def PairRegularityAcceptance (hform : form.IsNondegenerate)
    (lower upper : BraneData I M) (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ)
    (φ : ℝ → M → M) (gap : Chord A L₀ L₁ → ℝ) : Prop :=
  AdmissibleExponent p ∧ 0 < δ ∧ lower.Valid hform ∧ upper.Valid hform ∧ lower.support = L₀ ∧
  upper.support = L₁ ∧
    NondegeneratePair (I₀ := lower.model) (I₁ := upper.model)
      A hform lower.embedding upper.embedding φ ∧
    (∀ x, AdmissibleWeight δ (gap x) ∧ EndSpectralRealization A lower upper φ x (gap x)) ∧
    (∀ input output : Chord A L₀ L₁,
      ChordDecayAcceptance A input output δ (min (gap input) (gap output))) ∧
    (∀ input output : Chord A L₀ L₁, ∀ u : StripModuli input output,
      ∃ c : StripChart A input output p δ,
        c.Realized A input output lower upper ∧ u ∈ c.quotientChart.target) ∧
    ∀ input output : Chord A L₀ L₁, ∀ u : Strip input output, ¬ u.Nonstationary →
      ∃ c : StripSectionChart A input output p δ,
        c.SectionRealized A input output lower upper ∧
        ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
          (fderiv ℝ c.sectionMap b).IsFredholm ∧
          Surjective (fderiv ℝ c.sectionMap b) ∧ (fderiv ℝ c.sectionMap b).index = 0

/-- The prescribed chord parity agrees with the actual full-state CR index at
all actual strips, including stationary strips. No abstract expected index is used. -/
def PairIndexParityAcceptance (lower upper : BraneData I M)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) (degree : Chord A L₀ L₁ → ZMod 2) : Prop :=
  ∀ input output : Chord A L₀ L₁, ∀ u : Strip input output,
    ∃ c : StripSectionChart A input output p δ,
      c.SectionRealized A input output lower upper ∧
      ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
        ((fderiv ℝ c.sectionMap b).index : ZMod 2) = degree input - degree output

end JainFirst.NativeInterface.V2

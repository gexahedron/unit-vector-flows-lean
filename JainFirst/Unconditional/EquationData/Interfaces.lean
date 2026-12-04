module

public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.NativeInterface.V2.Boundary
public import JainFirst.Floer.UnaryStripPerturbations
public import JainFirst.Unconditional.Extraction.StripGauge
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts

/-!
# Physical data on the principal windows: statements (no proofs)

Blueprint action `equation-convergence--physical-data`. Its only input is the class
`OrdinaryStageFamily G φ a F aL` of the node `ordinary-stage-data`; no member is selected, so every
statement is for every member `P` and every stage `s`.

**The principal windows.** The principal components of the ordinary low-dimensional limits (strip
levels of broken strips, the strip carrying a minimal disc) are unary main components of the same
datum `P.data s`. A strip of a strip datum `A` is a native unary configuration whose polygon datum
on the two-punctured disc `d` is `UnaryStrip.polygonData A d` (one-form `H_t dt`, structure `J_t`,
`t` the intrinsic strip time); the quotients agree
(`NativeInterface.V2.unaryConfigurationModuliHomeomorph`). The reparametrization of a principal
level is the Möbius map of a strip translation, `levelGauge (dseq m) d' (c m)` (from the limit
domain `d'` to the domain `dseq m` of the `m`-th map), the gauge of the native producer
`parametrizedConverges_stripChain`. The locus of a principal component on `d'` is a subset of
`d'.surface` (the punctured disc, minus node flags if a disc is attached). The limit datum is the
same unary datum on `d'`.

**Shapes.** `PrincipalWindowDataConverges` is the clause `EquationConverges` of
`NativeInterface.V2.ParametrizedConverges` (`Boundary.lean:396`) at a principal vertex, and the
hypothesis of `equationConverges_almostComplexInChartAt`. `StripReadingDataConverges` is the pair
of hypotheses `hlow`, `hupp` of `exists_uniform_smallEnergy_strip` (lower translation reading and
half-turned upper reading of the strip) for the constant family of one stage datum.

The general statements `LevelGaugeInvariant`, `LevelGaugeDataConverges` are for an arbitrary
fixed strip datum: the data of a strip do not depend on the strip coordinate, so along level gauges
the pulled-back data form a constant sequence. Disc-bubble rescalings are not principal windows and
are not stated here.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.EquationData

open JainFirst.Floer JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false

/-! ## Any fixed strip datum -/

section General

variable {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Exact invariance: the unary datum of `A` on `d`, pulled back by the level gauge from `d'`,
is the unary datum of `A` on `d'`, at every point of the punctured disc of `d'`. -/
def LevelGaugeInvariant (A : StripData form) : Prop :=
  ∀ (d d' : PolygonDomain 1) (c : ℝ) (z : ℂ), z ∈ d'.surface → ∀ (v : ℂ) (x : M),
    NativeInterface.oneForm (UnaryStrip.polygonData A d) (affineRead (levelGauge d d' c) z)
        (fderiv ℝ (affineRead (levelGauge d d' c)) z v) x =
      NativeInterface.oneForm (UnaryStrip.polygonData A d') z v x ∧
    ((UnaryStrip.polygonData A d).complexStructure
        (affineRead (levelGauge d d' c) z)).toEndomorphism x =
      ((UnaryStrip.polygonData A d').complexStructure z).toEndomorphism x

/-- Convergence of the pulled-back unary data of `A` along level gauges, with every chart
derivative on compacts, in the shape of `EquationConverges`: any domains `dseq m`, any limit domain
`d'`, any translations `cs m`, any locus inside `d'.surface`. -/
def LevelGaugeDataConverges (A : StripData form) : Prop :=
  ∀ (dseq : ℕ → PolygonDomain 1) (d' : PolygonDomain 1) (cs : ℕ → ℝ) (locus : Set ℂ),
    locus ⊆ d'.surface →
    EquationConverges (I := I)
      (fun m ↦ NativeInterface.oneForm (UnaryStrip.polygonData A (dseq m)))
      (fun m w ↦ ((UnaryStrip.polygonData A (dseq m)).complexStructure w).toEndomorphism)
      (NativeInterface.oneForm (UnaryStrip.polygonData A d'))
      (fun w ↦ ((UnaryStrip.polygonData A d').complexStructure w).toEndomorphism)
      (fun m ↦ levelGauge (dseq m) d' (cs m)) locus

end General

/-! ## Every member of the class of ordinary-stage families -/

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- **Action `equation-convergence--physical-data`.** For every member `P` of the class, every
stage `s`, every sequence of principal windows (level gauges of strip translations from a limit
domain `d'`) and every locus in `d'.surface`, the pulled-back one-forms and almost complex
structures of the same datum `P.data s` converge, with all chart derivatives on compacts, to the
unary datum of `P.data s` on `d'`. -/
def PrincipalWindowDataConverges : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    (dseq : ℕ → PolygonDomain 1) (d' : PolygonDomain 1) (cs : ℕ → ℝ) (locus : Set ℂ),
    locus ⊆ d'.surface →
    EquationConverges (I := sphereProductModel (Dart E))
      (fun m ↦ NativeInterface.oneForm (UnaryStrip.polygonData (P.data s) (dseq m)))
      (fun m w ↦ ((UnaryStrip.polygonData (P.data s) (dseq m)).complexStructure w).toEndomorphism)
      (NativeInterface.oneForm (UnaryStrip.polygonData (P.data s) d'))
      (fun w ↦ ((UnaryStrip.polygonData (P.data s) d').complexStructure w).toEndomorphism)
      (fun m ↦ levelGauge (dseq m) d' (cs m)) locus

/-- The strip readings of the small-energy estimate (`exists_uniform_smallEnergy_strip`, hypotheses
`hlow`, `hupp`) for the constant family of the same datum `P.data s`, on every window `U`. -/
def StripReadingDataConverges : Prop :=
  ∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (U : Set (ℝ × ℝ)),
    HalfChartDataConvergeWithin (sphereProductForm (Dart E))
        (stripLowerJ fun _ ↦ P.data s) stripZero (stripLowerKt fun _ ↦ P.data s) U ∧
      HalfChartDataConvergeWithin (sphereProductForm (Dart E))
        (stripUpperJ fun _ ↦ P.data s) stripZero (stripUpperKt fun _ ↦ P.data s) U

end Members

end JainFirst.Unconditional.EquationData

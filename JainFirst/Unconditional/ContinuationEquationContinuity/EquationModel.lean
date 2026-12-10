module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Floer.V4.PairExistence.SpatialStripQuadratic
public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach

/-!
# The literal retained continuation equation as one Banach model

The source is allowed to vary through its true boundary trace spaces. Every
reader below is the reader of the original retained section after the supplied
linear source identification. The model equality is proved on its full actual
coordinate region, for arbitrary completed states, using the three original
weighted jet slots. In particular it retains the generally nonzero centre
offset and does not replace the section by its centre linearization.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource ContinuationBreakingFrames

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {Q B E H M Amb F : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : Q → C(Square, M)}
  (W : ∀ q : Q, FramedSectionAt K δ lower upper lowerBrane upperBrane input output A (centre q))
  (g : ∀ q : Q, B →L[ℝ] StripW1p δ (W q).planes 4)

local notation "Jet" => F × (Point →L[ℝ] F)
local notation "Y" => StripLp (E := E) 4
local notation "Raw" => StripLp (E := E × E × E) 4

/-- Actual unweighted values in the literal retained tube. -/
def equationValueReader (q : Q) : B →L[ℝ] (Point →ᵇ E) :=
  (W q).tube.fullBoundedValue.comp (g q)

/-- All three original weighted raw slots, on the fixed source. -/
def equationRawReader (q : Q) : B →L[ℝ] Raw :=
  (StripW1p δ (W q).planes 4).subtypeL.comp (g q)

def equationDsReader (q : Q) : B →L[ℝ] Y :=
  (((ContinuousLinearMap.fst ℝ E E).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).compLpL 4 ν).comp (equationRawReader W g q)

def equationDtReader (q : Q) : B →L[ℝ] Y :=
  (((ContinuousLinearMap.snd ℝ E E).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).compLpL 4 ν).comp (equationRawReader W g q)

def equationD0Reader (q : Q) : B →L[ℝ] Y :=
  ((ContinuousLinearMap.fst ℝ E (E × E)).compLpL 4 ν).comp (equationRawReader W g q)

/-- The literal original background, value reader, three weighted jet
readers and original offset; no replacement section is selected. -/
def equationParameter (q : Q) : RestoredBanachParameter B Jet E :=
  ((W q).background, equationValueReader W g q,
    (equationDsReader W g q, equationDtReader W g q, equationD0Reader W g q), (W q).offset)

/-- The equation on the fixed source is exactly the original section
evaluated after the supplied source identification. The target is the same
original L4 space, so its identification is the identity. -/
def pulledSection (q : Q) (x : B) : Y := (W q).sectionMap (g q x)

theorem pulledSection_zero (q : Q) : pulledSection W g q 0 = (W q).offset := by
  simp only [pulledSection, map_zero, FramedSectionAt.sectionMap_zero]

theorem equationReaders_ae (q : Q) (x : B) :
    ∀ᵐ z ∂ν,
      equationDsReader W g q x z = ((g q x).val z).2.1 ∧
      equationDtReader W g q x z = ((g q x).val z).2.2 ∧
      equationD0Reader W g q x z = ((g q x).val z).1 := by
  have hs := ((ContinuousLinearMap.fst ℝ E E).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).coeFn_compLpL (p := 4) (g q x).val
  have ht := ((ContinuousLinearMap.snd ℝ E E).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).coeFn_compLpL (p := 4) (g q x).val
  have h0 := (ContinuousLinearMap.fst ℝ E (E × E)).coeFn_compLpL (p := 4) (g q x).val
  filter_upwards [hs, ht, h0] with z hzs hzt hz0
  exact ⟨hzs, hzt, hz0⟩

/-- The actual tube region supplies the model's full open coefficient
domain, including the closure of the complete background/value range. -/
theorem equationParameter_mem_domain (q : Q) {x : B}
    (hx : g q x ∈ (W q).tube.region) :
    (equationParameter W g q, x) ∈ restoredParameterDomain A.domain A.radius := by
  change spatialGluingParameterPair (W q).background
    ((W q).tube.fullBoundedValue (g q x)) ∈
      boundedCompositionDomain (A.domain ×ˢ ball (0 : E) A.radius)
  apply spatialGluingParameterPair_mem_domain (W q).background_mem_domain
  rw [← (W q).tube_radius]
  rwa [(W q).tube.region_eq_fullBoundedValue_preimage] at hx

/-- The exact nonlinear model identity for every completed state in the
original coordinate region. The proof compares the three actual weighted
slots almost everywhere; it does not assume a smooth state or a solution. -/
theorem pulledSection_eq_banach (q : Q) (x : B)
    (hx : g q x ∈ (W q).tube.region) :
    let hH := contDiffOn_fiberHadamardFactor A.domain_open isOpen_ball
      (convex_ball (0 : E) A.radius) (mem_ball_self A.radius_pos) A.zeroth_smooth
    pulledSection W g q x =
      restoredBanachEquation A.principal (fiberHadamardFactor A.zeroth)
        A.domain A.radius A.principal_smooth.continuousOn hH.continuousOn
        (equationParameter W g q, x) := by
  dsimp only
  let hG := A.principal_smooth.mono
    (prod_mono subset_rfl (ball_subset_ball (W q).tube_radius.le))
  let hF := A.zeroth_smooth.mono
    (prod_mono subset_rfl (ball_subset_ball (W q).tube_radius.le))
  let hH := contDiffOn_fiberHadamardFactor A.domain_open isOpen_ball
    (convex_ball (0 : E) A.radius) (mem_ball_self A.radius_pos) A.zeroth_smooth
  have hSec := (W q).tube.spatialSection_factored_ae (W q).background
    A.domain A.domain_open A.principal A.zeroth hG hF
    (W q).background_mem_domain (g q x) hx
  have hModel := JainFirst.Pairwise.NativeTrineRestoredEquation.equation_ae
    (fun p : RestoredBanachParameter B Jet E ↦ p.1) (fun p ↦ p.2.1)
    (fun p ↦ p.2.2.1.1) (fun p ↦ p.2.2.1.2.1) (fun p ↦ p.2.2.1.2.2)
    (fun p ↦ p.2.2.2) A.principal (fiberHadamardFactor A.zeroth)
    A.domain A.radius A.principal_smooth.continuousOn hH.continuousOn
    (equationParameter W g q) x (equationParameter_mem_domain W g q hx)
  have hSum := Lp.coeFn_add ((W q).tube.spatialSection (W q).background
    A.domain A.domain_open A.principal A.zeroth hG hF (g q x)) (W q).offset
  change (W q).sectionMap (g q x) = _
  rw [(W q).section_eq]
  apply Lp.ext
  filter_upwards [hSec, hModel, hSum, equationReaders_ae W g q x]
    with z hsz hmz hsum hread
  change restoredBanachEquation A.principal (fiberHadamardFactor A.zeroth)
      A.domain A.radius A.principal_smooth.continuousOn hH.continuousOn
      (equationParameter W g q, x) z =
    (W q).offset z + equationDsReader W g q x z +
    A.principal ((W q).background z, (W q).tube.fullBoundedValue (g q x) z)
      (equationDtReader W g q x z) +
    fiberHadamardFactor A.zeroth
      ((W q).background z, (W q).tube.fullBoundedValue (g q x) z)
      (equationD0Reader W g q x z) at hmz
  rw [hsum, Pi.add_apply, hsz, hmz, hread.1, hread.2.1, hread.2.2]
  abel

/-- Parameter continuity is reduced to the actual bounded background,
value reader, full raw-jet reader and original offset. This hypothesis is
strictly below continuity of the nonlinear section or any of its derivatives. -/
theorem continuousOn_equationParameter [TopologicalSpace Q] (N : Set Q)
    (hBackground : ContinuousOn (fun q ↦ (W q).background) N)
    (hValue : ContinuousOn (equationValueReader W g) N)
    (hRaw : ContinuousOn (equationRawReader W g) N)
    (hOffset : ContinuousOn (fun q ↦ (W q).offset) N) :
    ContinuousOn (equationParameter W g) N := by
  have hs : ContinuousOn (equationDsReader W g) N := continuousOn_const.clm_comp hRaw
  have ht : ContinuousOn (equationDtReader W g) N := continuousOn_const.clm_comp hRaw
  have h0 : ContinuousOn (equationD0Reader W g) N := continuousOn_const.clm_comp hRaw
  exact hBackground.prodMk (hValue.prodMk ((hs.prodMk (ht.prodMk h0)).prodMk hOffset))

end JainFirst.Unconditional.ContinuationEquationContinuity

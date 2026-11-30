module

public import JainFirst.Analysis.SpatialJetSection
public import JainFirst.Native.StripNonlinearSection
public import JainFirst.Native.StripAnalysis.JetOperator
import all JainFirst.NativeInterface.V2.Strips
import all TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import all Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Spatial nonlinear sections on the literal weighted strip completion

The nonlinear section uses the three original weighted raw jet slots. Its
derivative is the generic native jet operator with the actual coefficient
field evaluated at the background, including its zeroth-order coefficient.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Analysis Slice.Block

set_option backward.isDefEq.respectTransparency false

variable {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "W" => StripW1p δ P p

/-- The first original slot is the already-weighted value. -/
def stripRawValue : W →L[ℝ] StripLp (E := V) p :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p ν).comp (StripW1p δ P p).subtypeL

theorem stripRawValue_ae (x : W) : stripRawValue δ P p x =ᵐ[ν] fun z ↦ (x.val z).1 :=
  (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL x.val

/-- The genuine variable first-order matrix acting on a raw value/derivative jet. -/
def spatialJetCoefficient (G B : Z → V →L[ℝ] V) (z : Z) : V × V × V →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) +
    (G z).comp ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
    (B z).comp (ContinuousLinearMap.fst ℝ V (V × V))

omit [ProperSpace Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z] in
theorem spatialJetCoefficient_apply (G B : Z → V →L[ℝ] V) (z : Z) (w : V × V × V) :
    spatialJetCoefficient G B z w = w.2.1 + G z w.2.2 + B z w.1 := rfl

omit [ProperSpace Z] [NormedSpace ℝ Z] in
theorem continuousOn_spatialJetCoefficient {G B : Z → V →L[ℝ] V} {U : Set Z}
    (hG : ContinuousOn G U) (hB : ContinuousOn B U) :
    ContinuousOn (spatialJetCoefficient G B) U :=
  (continuousOn_const.add (hG.clm_comp continuousOn_const)).add (hB.clm_comp continuousOn_const)

variable (background : BoundedContinuousFunction (ℝ × ℝ) Z)
variable (R : (StripW1p δ P p) →L[ℝ] BoundedContinuousFunction (ℝ × ℝ) Z)
variable (G B : Z → V →L[ℝ] V) (U : Set Z)
  (hG : ContinuousOn G U) (hB : ContinuousOn B U)

/-- The actual completed spatial nonlinear section. -/
def stripSpatialSection : W → StripLp (E := V) p :=
  spatialJetSection background R (stripRawDs δ P p) (stripRawDt δ P p)
    (stripRawValue δ P p) G B U hG hB

theorem stripSpatialSection_ae (x : W) (hx : x ∈ spatialJetRegion background R U) :
    stripSpatialSection δ P p background R G B U hG hB x =ᵐ[ν] fun z ↦
      (x.val z).2.1 + G (background z + R x z) (x.val z).2.2 +
        B (background z + R x z) (x.val z).1 := by
  filter_upwards [spatialJetSection_ae background R (stripRawDs δ P p) (stripRawDt δ P p)
    (stripRawValue δ P p) G B U hG hB x hx, stripRawDs_ae δ P p x,
    stripRawDt_ae δ P p x, stripRawValue_ae δ P p x] with z h hds hdt hval
  exact h.trans (by rw [hds, hdt, hval])

@[simp]
theorem stripSpatialSection_zero :
    stripSpatialSection δ P p background R G B U hG hB 0 = 0 :=
  spatialJetSection_zero background R (stripRawDs δ P p) (stripRawDt δ P p)
    (stripRawValue δ P p) G B U hG hB

/-- On a represented smooth section the value is precisely the growing weight
times the displayed spatial first-order expression. -/
theorem stripSpatialSection_smoothCore (ξ : ℝ × ℝ → V) (x : W)
    (hx : x ∈ spatialJetRegion background R U)
    (hjet : (x.val : ℝ × ℝ → V × V × V) =ᵐ[ν] stripJet δ ξ) :
    stripSpatialSection δ P p background R G B U hG hB x =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) •
        (fderivWithin ℝ ξ Floer.closedStrip z (1, 0) +
          G (background z + R x z) (fderivWithin ℝ ξ Floer.closedStrip z (0, 1)) +
          B (background z + R x z) (ξ z)) := by
  filter_upwards [stripSpatialSection_ae δ P p background R G B U hG hB x hx, hjet]
    with z h hraw
  rw [h, hraw]
  simp [stripJet, smul_add]

/-- The native variable operator has exactly the actual frozen coefficient field. -/
def stripSpatialLinearization : W →L[ℝ] StripLp (E := V) p :=
  stripJetOperator δ P p (BoundedContinuousFunction.toLpTop ν ℝ
    (boundedOpenComposition (spatialJetCoefficient G B) U
      (continuousOn_spatialJetCoefficient hG hB) background))

omit [NormedSpace ℝ Z] in
theorem stripSpatialLinearization_ae (hb : background ∈ boundedCompositionDomain U) (x : W) :
    stripSpatialLinearization δ P p background G B U hG hB x =ᵐ[ν] fun z ↦
      (x.val z).2.1 + G (background z) (x.val z).2.2 + B (background z) (x.val z).1 := by
  filter_upwards [stripJetOperator_ae δ P p (BoundedContinuousFunction.toLpTop ν ℝ
    (boundedOpenComposition (spatialJetCoefficient G B) U
      (continuousOn_spatialJetCoefficient hG hB) background)) x,
    BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ)
      (boundedOpenComposition (spatialJetCoefficient G B) U
        (continuousOn_spatialJetCoefficient hG hB) background)] with z h hcoeff
  exact h.trans (by rw [hcoeff, boundedOpenComposition_apply _ _ _ hb]; rfl)

omit [NormedSpace ℝ Z] in
theorem stripSpatialLinearization_eq_raw (hb : background ∈ boundedCompositionDomain U) :
    stripSpatialLinearization δ P p background G B U hG hB =
      stripRawDs δ P p + (openFeatureMultiplier G U hG background).comp (stripRawDt δ P p) +
        (openFeatureMultiplier B U hB background).comp (stripRawValue δ P p) := by
  ext1 x
  apply Lp.ext
  filter_upwards [stripSpatialLinearization_ae δ P p background G B U hG hB hb x,
    stripRawDs_ae δ P p x, stripRawDt_ae δ P p x, stripRawValue_ae δ P p x,
    openFeatureMultiplier_ae G U hG hb (stripRawDt δ P p x),
    openFeatureMultiplier_ae B U hB hb (stripRawValue δ P p x),
    Lp.coeFn_add (stripRawDs δ P p x)
      (openFeatureMultiplier G U hG background (stripRawDt δ P p x)),
    Lp.coeFn_add (stripRawDs δ P p x + openFeatureMultiplier G U hG background (stripRawDt δ P p x))
      (openFeatureMultiplier B U hB background (stripRawValue δ P p x))]
    with z hlinear hds hdt hval hGval hBval hsum htotal
  change stripSpatialLinearization δ P p background G B U hG hB x z =
    (stripRawDs δ P p x + openFeatureMultiplier G U hG background (stripRawDt δ P p x) +
      openFeatureMultiplier B U hB background (stripRawValue δ P p x)) z
  rw [hlinear, htotal, Pi.add_apply, hsum, Pi.add_apply, hGval, hBval, hds, hdt, hval]

variable {G B U}

theorem contDiffOn_stripSpatialSection (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞
      (stripSpatialSection δ P p background R G B U hG.continuousOn hB.continuousOn)
      (spatialJetRegion background R U) :=
  contDiffOn_spatialJetSection background R (stripRawDs δ P p) (stripRawDt δ P p)
    (stripRawValue δ P p) hU hG hB

/-- The actual Banach derivative is the actual native variable jet operator. -/
theorem hasFDerivAt_stripSpatialSection_zero (hU : IsOpen U)
    (hb : background ∈ boundedCompositionDomain U)
    (hG : ContDiffOn ℝ ∞ G U) (hB : ContDiffOn ℝ ∞ B U) :
    HasFDerivAt
      (stripSpatialSection δ P p background R G B U hG.continuousOn hB.continuousOn)
      (stripSpatialLinearization δ P p background G B U hG.continuousOn hB.continuousOn) 0 := by
  rw [stripSpatialLinearization_eq_raw δ P p background G B U hG.continuousOn hB.continuousOn hb]
  exact hasFDerivAt_spatialJetSection_zero background R (stripRawDs δ P p) (stripRawDt δ P p)
    (stripRawValue δ P p) hU hb hG hB

end JainFirst.Native.StripAnalysis

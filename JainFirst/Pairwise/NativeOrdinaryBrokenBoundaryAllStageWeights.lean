module

public import JainFirst.Unconditional.StageGluing.Recovery.Main
public import JainFirst.Pairwise.NativeGraphModuli
import all JainFirst.Pairwise.NativeGraphModuli
import all JainFirst.Pairwise.NativeGraphStrips

/-!
# Original quotient weights of every supplied all-stage correction

For any assignment of retained frames on the complete original broken-pair
carrier, one later neck works for every supplied correction clause: arbitrary
bounds, right inverses and regional zeros. Its literal native recovery and
original quotient have the component class sum, exponent sum and coefficient
product, including at the empty stage. The original local packet proves the
carrier finite; no finite-carrier or class-equality premise is supplied.

The threshold precedes all correction choices and coefficient units. The
general adapter neither chooses a zero nor asks for the `proper` field of
`AllStageCorrectionFamily`; any later coherent family can supply its own
zeros. The existing pointwise family is retained as a corollary. Identification
of every actual compactified end and construction of collars remain separate
geometric obligations.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
open JainFirst.Analysis JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Pairwise.GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap)
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.Correction (IsCorrection)
open JainFirst.Unconditional.StageGluing.BaseCorrection
  (AllStageBrokenConfigurations finite_allStageBrokenConfigurations)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance ordinaryAllStageWeightFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL rate δ : ℝ}
  {hε : 0 < εL} {hπ : εL < Real.pi}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {hw : StageWeight G φ P δ}
  {hreg : AllStripsRegular G φ P hw}

section SuppliedCorrection

variable {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v) (R : ℝ) {hR : W.frames.start ≤ R}
  {M r bound : ℝ}
  {Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
    StripW1p δ (W.restored R hR).nativeChart.planes 4}
  {x : StripW1p δ (W.restored R hR).nativeChart.planes 4}
  (h : IsCorrection (W.restored R hR) M r bound Q x)

/-- The original translation quotient of the literal native recovery of
this supplied correction, with its actual full endpoints and zero unchanged. -/
def correctedQuotient (hns : (correctedNativeStrip W R h).Nonstationary) :
    StripModuli input output :=
  stripPoint (P.data stage) input output ⟨correctedNativeStrip W R h, hns⟩

/-- The supplied correction's original quotient carries exactly the class
of its actual native recovery. -/
theorem correctedQuotient_polygonClass
    (hns : (correctedNativeStrip W R h).Nonstationary) :
    (correctedQuotient W R h hns).polygonClass = (correctedNativeStrip W R h).polygonClass :=
  StripModuli.polygonClass_mk _

end SuppliedCorrection

/-- One common neck works for every correction clause on any supplied
assignment of retained frames over the complete all-stage carrier. Every
inverse, zero and numerical bound is quantified after that neck. The original
quotient class, graph exponent and all unit/field coefficients are read from
the same supplied zero. No pointwise choice or `proper` field is required. -/
theorem exists_isCorrection_quotientCoefficientsNeck
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL)
    (hreg : AllStripsRegular G φ P hw)
    (W : ∀ b : AllStageBrokenConfigurations G φ P,
      RetainedFrames G φ hw b.left.val b.right.val) :
    ∃ N : ℝ, (∀ b : AllStageBrokenConfigurations G φ P, (W b).frames.start ≤ N) ∧
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ), N ≤ R →
        ∀ (hR : (W b).frames.start ≤ R) (M r bound : ℝ)
          (Q : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
            StripW1p δ ((W b).restored R hR).nativeChart.planes 4)
          (x : StripW1p δ ((W b).restored R hR).nativeChart.planes 4)
          (h : IsCorrection ((W b).restored R hR) M r bound Q x),
          ∃ hns : (correctedNativeStrip (W b) R h).Nonstationary,
            let q := correctedQuotient (W b) R h hns
            q.polygonClass = (carrierLeftPoint b).polygonClass +
                (carrierRightPoint b).polygonClass ∧
              stageModuliExponent G φ q = stageModuliExponent G φ (carrierLeftPoint b) +
                stageModuliExponent G φ (carrierRightPoint b) ∧
              (∀ {K : Type} [CommMonoid K] (f : E → Kˣ),
                (∏ e, f e ^ stageModuliExponent G φ q e) =
                  (∏ e, f e ^ stageModuliExponent G φ (carrierLeftPoint b) e) *
                    (∏ e, f e ^ stageModuliExponent G φ (carrierRightPoint b) e)) ∧
              (∀ {K : Type} [Field K] (f : E → Kˣ),
                stageModuliWeight G φ f q =
                  stageModuliWeight G φ f (carrierLeftPoint b) *
                    stageModuliWeight G φ f (carrierRightPoint b)) := by
  let _ : Finite (AllStageBrokenConfigurations G φ P) :=
    finite_allStageBrokenConfigurations G φ hPacket P hw hreg
  have hEach (b : AllStageBrokenConfigurations G φ P) :
      ∀ᶠ R : ℝ in atTop, (W b).frames.start ≤ R ∧
        ∀ (hR : (W b).frames.start ≤ R)
          (x : StripW1p δ ((W b).restored R hR).nativeChart.planes 4)
          (hx : x ∈ ((W b).restored R hR).nativeChart.region)
          (hz : ((W b).restored R hR).nativeChart.sectionMap x = 0),
          (NativeRestoredStage.retainedFrames_nativeStrip G φ (W b) R hR x hx hz).Nonstationary ∧
            (NativeRestoredStage.retainedFrames_nativeStrip G φ (W b) R hR x hx hz).polygonClass =
              (carrierLeftPoint b).polygonClass + (carrierRightPoint b).polygonClass := by
    filter_upwards [eventually_ge_atTop (W b).frames.start,
      NativeRestoredStage.eventually_retainedFrames_nativeStrip_nonstationary_allStage
        G φ P b.left.val b.right.val (W b) (Or.inl b.left.property),
      NativeRestoredStage.eventually_retainedFrames_nativeStrip_class_add_allStage
        G φ P b.left.val b.right.val (W b)] with R hStart hMoving hClass
    refine ⟨hStart, fun hR x hx hz ↦ ?_⟩
    exact ⟨hMoving hR x hx hz,
      (hClass hR x hx hz).trans (congrArg₂ (· + ·) (left_polygonClass b) (right_polygonClass b))⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Filter.eventually_all.2 hEach)
  refine ⟨N, fun b ↦ (hN N le_rfl b).1, ?_⟩
  intro b R hNeck hR M r bound Q x h
  have hNative := (hN R hNeck b).2 hR x h.2.2.2.2.1 h.2.2.2.2.2.2.1
  have hns : (correctedNativeStrip (W b) R h).Nonstationary := hNative.1
  let q := correctedQuotient (W b) R h hns
  have hClass : q.polygonClass =
      (carrierLeftPoint b).polygonClass + (carrierRightPoint b).polygonClass := by
    rw [correctedQuotient_polygonClass]
    exact hNative.2
  have hExponent : stageModuliExponent G φ q =
      stageModuliExponent G φ (carrierLeftPoint b) +
        stageModuliExponent G φ (carrierRightPoint b) := by
    unfold stageModuliExponent
    rw [hClass, map_add]
  have hMonomial : ∀ {K : Type} [CommMonoid K] (f : E → Kˣ),
      (∏ e, f e ^ stageModuliExponent G φ q e) =
        (∏ e, f e ^ stageModuliExponent G φ (carrierLeftPoint b) e) *
          (∏ e, f e ^ stageModuliExponent G φ (carrierRightPoint b) e) := by
    intro K _ f
    rw [hExponent]
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
  refine ⟨hns, hClass, hExponent, hMonomial, ?_⟩
  intro K _ f
  exact hMonomial f

namespace AllStageCorrectionFamily

/-- At one common later neck, the exact original quotient exponent is the
sum of the original component exponents on the whole all-stage carrier.
Its finiteness follows from the same packet and retained regularity. -/
theorem exists_quotientExponentNeck
    (A : AllStageCorrectionFamily P hw hreg)
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) :
    ∃ N : ℝ, ∃ hN : A.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        ∃ hns : (A.nativeStrip b R (hN.trans hR)).Nonstationary,
          stageModuliExponent G φ (A.quotient b R (hN.trans hR) hns) =
            stageModuliExponent G φ (carrierLeftPoint b) +
              stageModuliExponent G φ (carrierRightPoint b) := by
  obtain ⟨N, _hStart, h⟩ := exists_isCorrection_quotientCoefficientsNeck hPacket hreg
    (fun b ↦ retainedFrames G φ hw b.left.val b.right.val)
  refine ⟨max A.threshold N, le_max_left _ _, fun b R hR ↦ ?_⟩
  have hR₀ : A.threshold ≤ R := (le_max_left _ _).trans hR
  have hRN : N ≤ R := (le_max_right _ _).trans hR
  obtain ⟨hns, _hClass, hExponent, _hMonomial, _hWeight⟩ := h b R hRN
    ((A.frames_start_le b).trans hR₀) A.inverseBound A.radius
    (A.constant * Real.exp (-(A.rate * R)))
    (A.inverse b R hR₀) (A.correction b R hR₀) (A.isCorrection b R hR₀)
  exact ⟨hns, hExponent⟩

/-- The same common later neck works before choosing a coefficient
monoid or its edge units. Every actual corrected quotient has the product
of its two original component Laurent monomials, including at `∅`. -/
theorem exists_quotientUnitMonomialNeck
    (A : AllStageCorrectionFamily P hw hreg)
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) :
    ∃ N : ℝ, ∃ hN : A.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        ∃ hns : (A.nativeStrip b R (hN.trans hR)).Nonstationary,
          ∀ {K : Type} [CommMonoid K] (f : E → Kˣ),
            (∏ e, f e ^ stageModuliExponent G φ (A.quotient b R (hN.trans hR) hns) e) =
              (∏ e, f e ^ stageModuliExponent G φ (carrierLeftPoint b) e) *
                (∏ e, f e ^ stageModuliExponent G φ (carrierRightPoint b) e) := by
  obtain ⟨N, hN, h⟩ := A.exists_quotientExponentNeck hPacket
  refine ⟨N, hN, fun b R hR ↦ ?_⟩
  obtain ⟨hns, hExponent⟩ := h b R hR
  refine ⟨hns, ?_⟩
  intro K _ f
  rw [hExponent]
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- The original quotient coefficient is the product of the original
two component coefficients. The threshold is chosen before the field
and units, and no characteristic-two assumption is needed. -/
theorem exists_quotientStageWeightNeck
    (A : AllStageCorrectionFamily P hw hreg)
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) :
    ∃ N : ℝ, ∃ hN : A.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        ∃ hns : (A.nativeStrip b R (hN.trans hR)).Nonstationary,
          ∀ {K : Type} [Field K] (f : E → Kˣ),
            stageModuliWeight G φ f (A.quotient b R (hN.trans hR) hns) =
              stageModuliWeight G φ f (carrierLeftPoint b) *
                stageModuliWeight G φ f (carrierRightPoint b) := by
  obtain ⟨N, hN, h⟩ := A.exists_quotientUnitMonomialNeck hPacket
  refine ⟨N, hN, fun b R hR ↦ ?_⟩
  obtain ⟨hns, hWeight⟩ := h b R hR
  refine ⟨hns, ?_⟩
  intro K _ f
  exact hWeight f

end AllStageCorrectionFamily

/-- The completed-correction action's named all-stage family has the
original broken-pair coefficient product at one later common neck. Its
actual zero and quotient are retained at every stage, including `∅`,
under exactly the original packet, base-cap, weight and regularity data. -/
theorem allStageCorrectionFamily_exists_quotientStageWeightNeck
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi)
    {rate δ cap : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL)
    (hcap : BaseModelWeightCap G φ εL cap) (hd : δ < cap)
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) :
    let A := allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg
    ∃ N : ℝ, ∃ hN : A.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        ∃ hns : (A.nativeStrip b R (hN.trans hR)).Nonstationary,
          ∀ {K : Type} [Field K] (f : E → Kˣ),
            stageModuliWeight G φ f (A.quotient b R (hN.trans hR) hns) =
              stageModuliWeight G φ f (carrierLeftPoint b) *
                stageModuliWeight G φ f (carrierRightPoint b) :=
  (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).exists_quotientStageWeightNeck
    hPacket

end JainFirst.Unconditional.StageGluing.Recovery

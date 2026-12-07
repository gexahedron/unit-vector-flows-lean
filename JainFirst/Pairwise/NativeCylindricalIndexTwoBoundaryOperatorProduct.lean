module

public import JainFirst.Native.StripAnalysis.StripThreePieceDefect
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
public import JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Native.BlockF2FibreFieldTransport

/-! The cutoff product rule for the cylindrical boundary calculation is
read on the original raw first jets. Sliding an exterior patch introduces
its actual directional slope, not a second freely chosen two-ended
weight. The exact remaining scalar is the difference of the two slopes.
The middle model keeps the whole smooth weight transition.

This file does not construct an operator for a non-solution preglue or
assert the physical coefficient bounds on the selected pair. Those are
separate attachment obligations. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.OperatorProduct

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)

section LocalDefect

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Jet" => (E × E × E)
local notation "Endo" => (E →L[ℝ] E)
local notation "Symbol" => (Jet →L[ℝ] E)
local notation "Coeff" => (Lp Symbol ∞ ν)
local notation "Planes" => (Bool → ℝ → Submodule ℝ E)

private theorem aligned_commutator_norm (G G₀ B : Endo) :
    ‖G.comp B - B.comp G₀‖ ≤ ‖G-G₀‖*‖B‖ +
      2*‖G₀‖*‖B-ContinuousLinearMap.id ℝ E‖ := by
  let I := ContinuousLinearMap.id ℝ E
  have h : G.comp B - B.comp G₀ =
      (G-G₀).comp B + G₀.comp (B-I) - (B-I).comp G₀ := by
    simp only [I,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp]
    abel
  rw [h]
  calc
    _ ≤ ‖(G-G₀).comp B‖ + ‖G₀.comp (B-I)‖ + ‖(B-I).comp G₀‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖G-G₀‖*‖B‖ + ‖G₀‖*‖B-I‖ + ‖B-I‖*‖G₀‖ :=
      add_le_add (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_comp_le _ _)) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = _ := by ring

/-- The actual two moving-frame symbols have exact unit longitudinal
coefficient. The value slot contains both first derivatives of the
relative frame and the genuine difference of logarithmic weight slopes.
No bound on either individual weight slope is used in their comparison. -/
theorem norm_exterior_weighted_symbol_defect
    (G : Point → Endo) (z : Point) (A A₀ : Symbol) (J J₀ K K₀ : Endo) (a b : ℝ)
    (hA : ∀ j : Jet, A j = j.2.1+J j.2.2+(K-a • ContinuousLinearMap.id ℝ E) j.1)
    (hA₀ : ∀ j : Jet, A₀ j = j.2.1+J₀ j.2.2+(K₀-b • ContinuousLinearMap.id ℝ E) j.1) :
    ‖A.comp (stripFibreJetField G z)-(G z).comp A₀‖ ≤
      (1+‖J‖)*‖fderiv ℝ G z‖ +
      (‖J-J₀‖+‖K-K₀‖+|b-a|)*‖G z‖ +
      2*(‖J₀‖+‖K₀‖)*‖G z-ContinuousLinearMap.id ℝ E‖ := by
  let B := G z
  let f := fderiv ℝ G z
  let I := ContinuousLinearMap.id ℝ E
  have hF₁ : ‖f ((1,0) : Point)‖ ≤ ‖f‖ := by simpa using f.le_opNorm (1,0)
  have hF₂ : ‖f ((0,1) : Point)‖ ≤ ‖f‖ := by simpa using f.le_opNorm (0,1)
  have hD := norm_spliceSymbol_commutator_le G z A A₀ J J₀ (K-a • I) (K₀-b • I) hA hA₀
  change _ ≤ ‖f (1,0)+J.comp (f (0,1))+(K-a • I).comp B-B.comp (K₀-b • I)‖ +
    ‖J.comp B-B.comp J₀‖ at hD
  rw [add_sub_assoc, scalar_corrected_splice_symbol K K₀ B a b] at hD
  have hJet : ‖f (1,0)+J.comp (f (0,1))‖ ≤ ‖f‖+‖J‖*‖f‖ := by
    exact (norm_add_le _ _).trans (add_le_add hF₁
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hF₂ (norm_nonneg _))))
  have hVal : ‖K.comp B-B.comp K₀+(b-a) • B‖ ≤
      (‖K-K₀‖*‖B‖+2*‖K₀‖*‖B-I‖)+|b-a| * ‖B‖ := by
    refine (norm_add_le _ _).trans (add_le_add (aligned_commutator_norm K K₀ B) ?_)
    rw [norm_smul,Real.norm_eq_abs]
  apply hD.trans
  apply ((add_le_add ((norm_add_le _ _).trans (add_le_add hJet hVal))
    (aligned_commutator_norm J J₀ B))).trans_eq
  change _ = (1+‖J‖)*‖f‖ + (‖J-J₀‖+‖K-K₀‖+|b-a|)*‖B‖ +
    2*(‖J₀‖+‖K₀‖)*‖B-I‖
  ring

/-- Attach the pointwise estimate to the literal smooth conjugate of the
original selected δ-weight operator and the shifted directional exterior
operator. The scalar term is `b - logDeriv(δ,s)`, never `±δ` by fiat. -/
theorem exterior_smoothWeight_symbol_defect_ae
    (A N : Coeff) (δ b shift : ℝ) (G J J₀ K K₀ : Point → Endo)
    (hA : ∀ᵐ z ∂ν, ∀ j : Jet, A z j = j.2.1+J z j.2.2+K z j.1)
    (hN : ∀ᵐ z ∂ν, ∀ j : Jet, N z j = j.2.1+J₀ z j.2.2+K₀ z j.1) :
    ∀ᵐ z ∂ν,
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp (stripFibreJetField G z) -
        (G z).comp (stripDirectionalSymbol N b (z+(shift,0)))‖ ≤
      (1+‖J z‖)*‖fderiv ℝ G z‖ +
      (‖J z-J₀ (z+(shift,0))‖+‖K z-K₀ (z+(shift,0))‖+
        |b-stripWeightLogDerivative δ z.1|)*‖G z‖ +
      2*(‖J₀ (z+(shift,0))‖+‖K₀ (z+(shift,0))‖)*
        ‖G z-ContinuousLinearMap.id ℝ E‖ := by
  have heN : ∀ᵐ z ∂ν, ∀ j : Jet,
      stripDirectionalSymbol N b (z+(shift,0)) j =
        N (z+(shift,0)) j - b • j.1 :=
    (measurePreserving_nativeStripShift shift).quasiMeasurePreserving.tendsto_ae.eventually
      (stripDirectionalSymbol_ae N b)
  have heN₀ : ∀ᵐ z ∂ν, ∀ j : Jet, N (z+(shift,0)) j =
      j.2.1+J₀ (z+(shift,0)) j.2.2+K₀ (z+(shift,0)) j.1 :=
    (measurePreserving_nativeStripShift shift).quasiMeasurePreserving.tendsto_ae.eventually hN
  filter_upwards [stripSmoothWeightSpliceSymbol_ae A δ, heN, hA, heN₀]
    with z ha hn hAz hNz
  apply norm_exterior_weighted_symbol_defect G z _ _ (J z) (J₀ (z+(shift,0)))
    (K z) (K₀ (z+(shift,0))) (stripWeightLogDerivative δ z.1) b
  · intro j
    rw [ha,hAz,sub_apply,smul_apply,ContinuousLinearMap.id_apply,add_sub_assoc]
  · intro j
    rw [hn,hNz,sub_apply,smul_apply,ContinuousLinearMap.id_apply,add_sub_assoc]

/-- The selected smooth two-ended weight differs from the true signed
exterior model by a uniform squared inverse distance on either growing
outer patch. The transition at the middle is not replaced. -/
theorem exterior_logSlope_defect_le {δ R s : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hs : R/16 ≤ |s|) :
    |(if 0 ≤ s then δ else -δ) - stripWeightLogDerivative δ s| ≤ δ/(R/16)^2 := by
  have hRp : 0 < R/16 := by positivity
  have hsp : 0 < |s| := hRp.trans_le hs
  rw [abs_sub_comm]
  refine (abs_stripWeightLogDerivative_sub_directional_le hδ (abs_pos.mp hsp)).trans ?_
  gcongr

/-- In the completed operator the genuine long source cutoff adds only
its `O(1/R)` longitudinal product-rule term. The comparison is made on
actual geometric `StripFibreMap` source and target spaces, not on all
formal or unconstrained jets. -/
theorem norm_completed_weighted_exterior_cutoff_defect
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {R : ℝ} (hR : 0 < R) (i : Fin 3)
    {P Q : Planes} (a : ℝ) (B : StripFibreMap (shiftedStripPlanes P a) Q)
    (U : Set Point) (hU : IsOpen U) (G : Point → Endo)
    (hB : B.toFun = fun z ↦ threeStripSourceWeight R i z.1 • G z)
    (hSupp : Prod.fst ⁻¹' tsupport (threeStripSourceWeight R i) ⊆ U)
    (hGs : ContDiffOn ℝ ∞ G (U ∩ closedStrip))
    (A N : Coeff) (δ b : ℝ) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hGv : ∀ z ∈ U ∩ openStrip, ‖G z‖ ≤ C)
    (hA : ∀ᵐ z ∂ν, ∀ v : E, A z (0,v,0) = v)
    (hCompare : ∀ᵐ z ∂ν, z ∈ U →
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp (stripFibreJetField G z) -
        (G z).comp (stripDirectionalSymbol N b (z+(a,0)))‖ ≤ ε) :
    ‖(stripJetOperator 0 Q p (stripSmoothWeightSpliceSymbol A δ)).comp (nativeFibrePatch p a B) -
      (nativeFibreMerge p a B).comp (stripJetOperator 0 P p (stripDirectionalSymbol N b))‖ ≤
        ε+(64*cutoffDerivativeBound/R)*C := by
  have hUnit : ∀ᵐ z ∂ν, ∀ v : E, stripSmoothWeightSpliceSymbol A δ z (0,v,0) = v := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae A δ,hA] with z hAz hSlot v
    simp only [hAz,hSlot,smul_zero,sub_zero]
  exact norm_nativeFibre_spliceCommutator_le p a B _ _
    (add_nonneg hε (mul_nonneg (div_nonneg
      (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hR.le) hC))
    (norm_threeStripSource_cutoff_symbol_defect hR i B U hU G hB hSupp hGs _ _ a
      hε hC hGv hUnit hCompare)

end LocalDefect

section RetainedOperator

local notation "Square" => (ChordInterval × ChordInterval)
local instance exponentFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
variable {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square,M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

/-- The coefficient transport on the selected weighted section starts
with its literal `linearization`, not a different derivative admitted on
an equivalent space. The gauge uses exactly its selected planes and δ. -/
theorem retained_linearization_smoothWeight_identity
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) :
    (stripJetOperator 0 planes 4 (stripSmoothWeightSpliceSymbol C.centreSymbol δ)).comp
        (stripWeightGauge δ 0 planes 4).toContinuousLinearMap =
      (stripWeightTargetGauge (V := E) δ 4).toContinuousLinearMap.comp C.linearization := by
  rw [C.linearization_eq_centreSymbol]
  apply stripJetOperator_smoothWeightSplice_gauge
  filter_upwards [C.centreSymbol_ae] with z hz v
  simp only [hz,map_zero,add_zero]

end RetainedOperator

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.OperatorProduct

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.OperatorProduct.norm_completed_weighted_exterior_cutoff_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.OperatorProduct.norm_completed_weighted_exterior_cutoff_defect

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.OperatorProduct.retained_linearization_smoothWeight_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.OperatorProduct.retained_linearization_smoothWeight_identity

module

public import JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
public import JainFirst.Native.BlockF2WeightGauge
public import TauCeti.Analysis.Fredholm.Basic

/-!
# The original index-zero continuation component inverse

UNCOMPILED RESEARCH CANDIDATE.

The Fredholm, onto and index-zero hypotheses concern the literal state
derivative of the original retained chart at the original represented
state. They are the component properties used by the breaking argument.

The first theorem works for every actual coefficient of that same
derivative. It therefore also applies to the coefficient already chosen
by a central cutoff supplier: no equality between independent coefficient
choices is asserted. The second theorem constructs a coefficient from
the retained readout and chooses its bounded two-sided inverse before
any neck parameter. The only gauge used is the genuine smooth-weight
continuous linear equivalence; no translation is involved.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E A X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}

local instance centralInverseFibreProper : ProperSpace E := FiniteDimensional.proper ℝ E
local instance centralInverseJetProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

local notation "Jet" => (X × (Point →L[ℝ] X))
local notation "Chart" => RetainedNativeChart (Z := Jet) family δ lower upper
  lowerBrane upperBrane input output

variable {incl : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}

/-- Every bounded coefficient of the same original index-zero regular
state has an invertible smooth-weight operator on the unweighted carrier.
The index-zero assumption is attached to the actual derivative at x. -/
theorem originalRetainedState_smoothCoefficient_isInvertible
    {C : Chart} {x : StripW1p δ C.planes 4} (a : HilbertParameters)
    (hFred : (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x).IsFredholm)
    (hOnto : Surjective (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x))
    (hIndex : (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x).index = 0)
    (N : Lp ((E × E × E) →L[ℝ] E) ∞ ν)
    (hN : fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x =
      stripJetOperator δ C.planes 4 N)
    (hLong : ∀ᵐ z ∂ν, ∀ v : E, N z (0, v, 0) = v) :
    (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).IsInvertible := by
  let D := fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x
  have hBij : Bijective D :=
    D.bijective_of_surjective_of_index_eq_zero hFred.finite_ker hOnto hIndex
  have hInv : D.IsInvertible :=
    ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr ⟨hFred, hBij⟩
  let Dzero := stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)
  let G := JainFirst.Native.Slice.Block.stripWeightGauge δ 0 C.planes 4
  let T := JainFirst.Native.Slice.Block.stripWeightTargetGauge (V := E) δ 4
  have hGauge := stripJetOperator_smoothWeightSplice_gauge C.planes 4 N δ hLong
  rw [← hN] at hGauge
  change Dzero.comp G.toContinuousLinearMap = T.toContinuousLinearMap.comp D at hGauge
  obtain ⟨e, he⟩ := hInv
  refine ⟨G.symm.trans (e.trans T), ?_⟩
  apply ContinuousLinearMap.ext
  intro y
  have h := DFunLike.congr_fun hGauge (G.symm y)
  have he' := DFunLike.congr_fun he (G.symm y)
  change Dzero (G (G.symm y)) = T (D (G.symm y)) at h
  change T (e (G.symm y)) = Dzero y
  rw [G.apply_symm_apply] at h
  exact (congrArg T he').trans h.symm

/-- Construct the literal coefficient and a two-sided central component
inverse from the same retained state. The resulting positive norm bound
is fixed before every later neck, and the kernel dimension is zero.

This is an initial choice of coefficient and inverse only. It neither
selects nor changes C, x, the parameter, the weight, the radius, the
boundary planes, or the represented continuation component. -/
theorem RetainedReadoutAt.exists_indexZero_componentInverse
    {C : Chart} {x : StripW1p δ C.planes 4} (g : RetainedReadoutAt
      (E := E) (A := A) (X := X) (H := H) (M := M) (I := I)
      (form := form) (D₀ := D₀) (Pminus := Pminus) (Pplus := Pplus) (O := O) (K := K)
      (family := family) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output)
      (incl := incl) (C := C) (x := x))
    (hδ : 0 ≤ δ) (a : HilbertParameters)
    (hFred : (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x).IsFredholm)
    (hOnto : Surjective (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x))
    (hIndex : (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x).index = 0) :
    ∃ N : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x = stripJetOperator δ C.planes 4 N ∧
      (∀ᵐ z ∂ν, ∀ v : E, N z (0, v, 0) = v) ∧
      (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).IsInvertible ∧
      FiniteDimensional ℝ
        (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).ker ∧
      Module.finrank ℝ
        (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).ker = 0 ∧
      ∃ Q : StripLp (E := E) 4 →L[ℝ] StripW1p 0 C.planes 4,
        ∃ B : ℝ, 0 < B ∧
          (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).comp Q =
            ContinuousLinearMap.id ℝ (StripLp (E := E) 4) ∧
          Q.comp (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)) =
            ContinuousLinearMap.id ℝ (StripW1p 0 C.planes 4) ∧
          ‖Q‖ ≤ B := by
  obtain ⟨N, _, hN, hLong⟩ := g.exists_stateCoefficient hδ a
  let Dzero := stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)
  have hInv : Dzero.IsInvertible :=
    originalRetainedState_smoothCoefficient_isInvertible a hFred hOnto hIndex N hN hLong
  have hRank : Module.finrank ℝ Dzero.ker = 0 :=
    (Dzero.finrank_ker_eq_iff_index_eq hInv.surjective).mpr
      (by simpa only [Nat.cast_zero] using Dzero.index_eq_zero_of_bijective hInv.bijective)
  refine ⟨N, hN, hLong, hInv, hInv.isFredholm.finite_ker, hRank,
    Dzero.inverse, max 1 ‖Dzero.inverse‖,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hInv.self_comp_inverse, hInv.inverse_comp_self, le_max_right _ _⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

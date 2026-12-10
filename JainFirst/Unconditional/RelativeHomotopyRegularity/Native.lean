module

public import JainFirst.Unconditional.RelativeHomotopyRegularity.Selection
public import JainFirst.Unconditional.RelativeHomotopyRegularity.Reassociate

/-!
# One relative parameter for the original native operators

This is the consumer of the separately constructed native chart cover.
Each representation retains the literal section zero, physical map, neck,
relative parameter and derivative transport. A zero homeomorphism by itself
does not identify derivatives: the precise continuous-linear conjugacy is
an explicit input. The identity face uses its original state operator.

The geometric producers remain prerequisites. This file constructs the
common parameter from smoothness, Fredholmness and universal surjectivity;
it never assumes a residual regularity predicate or a chosen good parameter.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

set_option autoImplicit false

section NativeRepresentations

variable {ι N Maps P : Type*} (X Y : ι → Type*) (E T : N → Type*)
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  [∀ n, NormedAddCommGroup (T n)] [∀ n, NormedSpace ℝ (T n)]
  (F : ∀ i, (X i × ℝ) × P → Y i)
  (U : ∀ i, Set ((X i × ℝ) × P))
  (physicalMap : ∀ i, (X i × ℝ) × P → Maps)
  (nativeNeck : N → ℝ) (nativeParameter : N → P) (nativeMap : N → Maps)
  (nativeOperator : ∀ n, (E n × ℝ) →L[ℝ] T n)

/-- An exact representation of one original native zero. Its state,
neck, parameter and map all belong to the supplied original section.
The source coordinate change preserves the geometric line. -/
structure NativeRepresentation (n : N) where
  chart : ι
  state : X chart
  mem_source : ((state, nativeNeck n), nativeParameter n) ∈ U chart
  zero : F chart ((state, nativeNeck n), nativeParameter n) = 0
  physical_eq : physicalMap chart ((state, nativeNeck n), nativeParameter n) = nativeMap n
  sourceEquiv : (E n × ℝ) ≃L[ℝ] (X chart × ℝ)
  source_neck : ∀ v, (sourceEquiv v).2 = v.2
  targetEquiv : Y chart ≃L[ℝ] T n
  operator_eq : nativeOperator n = targetEquiv.toContinuousLinearMap.comp
    ((fderiv ℝ (fun q : X chart × ℝ ↦ F chart (q, nativeParameter n))
      (state, nativeNeck n)).comp sourceEquiv.toContinuousLinearMap)

variable {X Y E T F U physicalMap nativeNeck nativeParameter nativeMap nativeOperator}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Every exact representation transfers the selected chart derivative
to the same native operator. No new chart or regularity predicate is chosen. -/
theorem NativeRepresentation.surjective_of_positiveRegularParameter
    {c : P} (hRegular : PositiveRegularParameter F U c) {n : N}
    (R : NativeRepresentation X Y E T F U physicalMap nativeNeck nativeParameter
      nativeMap nativeOperator n)
    (hc : nativeParameter n = c) (hτ : 0 < nativeNeck n) :
    Surjective (nativeOperator n) := by
  have hRegular' : PositiveRegularParameter F U (nativeParameter n) := hc.symm ▸ hRegular
  have hChart := hRegular' R.chart (R.state, nativeNeck n) R.mem_source R.zero hτ
  rw [R.operator_eq]
  exact R.targetEquiv.surjective.comp (hChart.comp R.sourceEquiv.surjective)

/-- State surjectivity at the identity face implies state-plus-neck
surjectivity by inserting zero neck velocity in the same native operator. -/
theorem native_identity_surjective {n : N}
    (hState : Surjective ((nativeOperator n).comp
      (ContinuousLinearMap.inl ℝ (E n) ℝ))) :
    Surjective (nativeOperator n) := by
  intro y
  obtain ⟨x, hx⟩ := hState y
  exact ⟨(x, 0), hx⟩

end NativeRepresentations

section NativeSelection

variable {ι N Maps P : Type*} [Countable ι]
  (X Y : ι → Type*) (E T : N → Type*)
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, CompleteSpace (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  [∀ i, CompleteSpace (Y i)]
  [∀ i, SecondCountableTopology ((X i × ℝ) × P)]
  [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℝ (E n)]
  [∀ n, NormedAddCommGroup (T n)] [∀ n, NormedSpace ℝ (T n)]
  (F : ∀ i, (X i × ℝ) × P → Y i)
  (U : ∀ i, Set ((X i × ℝ) × P))
  (physicalMap : ∀ i, (X i × ℝ) × P → Maps)
  (nativeNeck : N → ℝ) (nativeParameter : N → P) (nativeMap : N → Maps)
  (nativeOperator : ∀ n, (E n × ℝ) →L[ℝ] T n)
  (hSmooth : ∀ i z, z ∈ U i → 0 < z.1.2 → F i z = 0 →
    ContDiffAt ℝ ∞ (F i) z)
  (hFredholm : ∀ i z, z ∈ U i → 0 < z.1.2 → F i z = 0 →
    ((fderiv ℝ (F i) z).comp (ContinuousLinearMap.inl ℝ (X i × ℝ) P)).IsFredholm)
  (hTotalOnto : ∀ i z, z ∈ U i → 0 < z.1.2 → F i z = 0 →
    Surjective (fderiv ℝ (F i) z))
  (hCover : ∀ n, 0 < nativeNeck n → Nonempty
    (NativeRepresentation X Y E T F U physicalMap nativeNeck nativeParameter
      nativeMap nativeOperator n))
  (hIdentity : ∀ n, nativeNeck n = 0 →
    Surjective ((nativeOperator n).comp (ContinuousLinearMap.inl ℝ (E n) ℝ)))

include hSmooth hFredholm hTotalOnto hCover hIdentity in
/-- A single relative parameter in an arbitrarily prescribed nonempty
open set makes every required nonnegative-neck native operator onto.
The same parameter also makes all positive-neck chart zeros regular.
All stages, full chord pairs and family requirements may be included in
the one countable index. The native carrier itself need not be countable. -/
theorem exists_nativeRegularParameter_mem_open
    {V : Set P} (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ c ∈ V, PositiveRegularParameter F U c ∧
      ∀ n, nativeParameter n = c → 0 ≤ nativeNeck n →
        Surjective (nativeOperator n) := by
  obtain ⟨c, hc, hRegular⟩ := exists_positiveRegularParameter_mem_open
    F U hSmooth hFredholm hTotalOnto hV hne
  refine ⟨c, hc, hRegular, ?_⟩
  intro n hn hτ
  rcases eq_or_lt_of_le hτ with hzero | hpositive
  · exact native_identity_surjective (hIdentity n hzero.symm)
  · obtain ⟨R⟩ := hCover n hpositive
    exact R.surjective_of_positiveRegularParameter hRegular hn hpositive

include hSmooth hFredholm hTotalOnto hCover hIdentity in
/-- The same global native selection lies in any positive-radius ball,
which can therefore be fixed before the paper's curvature estimate. -/
theorem exists_nativeRegularParameter_mem_ball (c₀ : P) {r : ℝ} (hr : 0 < r) :
    ∃ c ∈ Metric.ball c₀ r, PositiveRegularParameter F U c ∧
      ∀ n, nativeParameter n = c → 0 ≤ nativeNeck n →
        Surjective (nativeOperator n) :=
  exists_nativeRegularParameter_mem_open X Y E T F U physicalMap nativeNeck
    nativeParameter nativeMap nativeOperator hSmooth hFredholm hTotalOnto
    hCover hIdentity Metric.isOpen_ball ⟨c₀, Metric.mem_ball_self hr⟩

end NativeSelection

end JainFirst.Unconditional.RelativeHomotopyRegularity

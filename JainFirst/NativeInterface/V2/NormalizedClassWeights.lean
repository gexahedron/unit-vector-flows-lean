module

public import JainFirst.Floer.ConfigurationEndCharges
public import JainFirst.NativeInterface.V2.Weights
import all JainFirst.NativeInterface.V2.Weights
import all JainFirst.NativeInterface.Weights
import all JainFirst.Floer.ChordReversalChains
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.DiscPotential

/-! Chord gauge transport for the actual signed configuration classes. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M O k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L)

private theorem chordEndChain_eq_labelled (a b : O) (x : D.Generators a b) :
    chordEndChain D a b x =
      Floer.labelledChordEndChain L a b x.val x.property.1 x.property.2.1 := rfl

/-- The boundary identity required by the native weight interface holds
for every actual counted configuration, in every arity. -/
theorem configurationClass_boundary {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u : D.Configurations X x z) :
    PolygonClass.boundary (X := TopCat.of M) L (D.configurationClass X x z u) =
      (∑ i, chordEndChain D (X i.castSucc) (X i.succ) (x i)) -
        chordEndChain D (X 0) (X (Fin.last n)) z := by
  simpa only [chordEndChain_eq_labelled] using
    D.configurationClass_boundary_endCharges X x z u

variable [Field k]
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
  (β₀ β₁ : ∀ a, BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) (L a))
    (ModuleCat.of ℤ (Additive kˣ)) χ)

/-- An actual cone cochain changes open weights by its chord gauges and
leaves all closed-disc evaluations unchanged. No count or gluing premise is needed. -/
theorem allNormalizationTransport : AllNormalizationTransportAcceptance D β₀ := by
  intro cochain
  constructor
  · intro n X x z u
    dsimp only
    rw [configurationClass_boundary, map_sub, map_sum]
    change Additive.toMul (α := kˣ) (PolygonClass.evaluate (X := TopCat.of M) L β₀
      (D.configurationClass X x z u)) *
      ((∏ i, (cochain (chordEndChain D (X i.castSucc) (X i.succ) (x i))).toMul) /
        (cochain (chordEndChain D (X 0) (X (Fin.last n)) z)).toMul) = _
    simp only [twistedWeight, div_eq_mul_inv]
    ac_rfl
  · intro a B
    rw [PolygonClass.boundary_disc, map_zero, add_zero, PolygonClass.evaluate_disc]

/-- A specified cochain difference between evaluations supplies the full
normalization realization, including the proved geometric boundary identity. -/
theorem chordNormalizationRealization_of_cochain
    (cochain : ↥((polygonComplex (TopCat.of M) L).X 1) →ₗ[ℤ] Additive kˣ)
    (hcochain : ∀ B : RelativeClass L,
      PolygonClass.evaluate (X := TopCat.of M) L β₁ B =
        PolygonClass.evaluate (X := TopCat.of M) L β₀ B +
          cochain (PolygonClass.boundary (X := TopCat.of M) L B)) :
    ChordNormalizationRealization D β₀ β₁
      (fun a b x ↦ Additive.toMul (cochain (chordEndChain D a b x))) := by
  exact ⟨cochain, hcochain, fun _ _ _ ↦ rfl,
    fun _ X x z u ↦ configurationClass_boundary D X x z u⟩

/-- The same actual cochain gives chord gauge transport in every arity. -/
theorem chordGaugeTransport_of_normalization
    {g : ∀ a b, D.Generators a b → kˣ}
    (h : ChordNormalizationRealization D β₀ β₁ g) :
    ChordGaugeTransportAcceptance D β₀ β₁ g := by
  refine ⟨h, ?_⟩
  obtain ⟨cochain, hcochain, hg, _⟩ := h
  intro n X x z u
  change Additive.toMul (PolygonClass.evaluate (X := TopCat.of M) L β₁
    (D.configurationClass X x z u)) = _
  rw [hcochain]
  simpa only [hg] using (allNormalizationTransport D β₀ cochain).1 n X x z u

/-- Keeping the chosen evaluation uses the actual zero cochain and the
identity chord gauge. -/
theorem chordGaugeTransport_identity :
    ChordGaugeTransportAcceptance D β₀ β₀ (fun _ _ _ ↦ 1) := by
  apply chordGaugeTransport_of_normalization
  refine ⟨0, ?_, ?_, ?_⟩
  · intro B
    simp
  · intro a b x
    rfl
  · intro n X x z u
    exact configurationClass_boundary D X x z u

/-- A realized cochain normalization preserves the actual finite disc
potential at every point, with the same geometric evaluation fibres. -/
theorem potentialInvariance_of_normalization
    {g : ∀ a b, D.Generators a b → kˣ}
    (h : ChordNormalizationRealization D β₀ β₁ g)
    (J : O → SmoothAlmostComplexStructure I M)
    (μ : ∀ a, Floer.DiscClass (L a) → ℤ)
    (finiteFibres : ∀ a (p : L a),
      Finite (Floer.MaslovTwoEvaluationFiber (J a) (μ a) p)) :
    PotentialInvarianceAcceptance β₀ β₁ J μ finiteFibres := by
  let := finiteFibres
  intro a p
  unfold Floer.discPotential
  apply Finset.sum_congr rfl
  intro u _
  rw [normalization_disc_evaluation_eq D β₀ β₁ h]

end JainFirst.NativeInterface.V2

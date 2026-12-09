module

public import JainFirst.Pairwise.NativeTrineCorrectionRecovery
public import JainFirst.Pairwise.TrineHeightGluingNativeIndex
public import JainFirst.Pairwise.TrineHeightGluingClassNative
public import JainFirst.Pairwise.TrineHeightGluingNativeCurve

/-!
# Invariants and native quotient charts of actual recovered corrections

The native strip is constructed from the same correction before any class,
energy, index or quotient result is applied. None of the conclusions below
assumes the existence of an exact native recovery. Before-datum weight caps
and the retained physical correction families have the original quantifiers.
-/

public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTorusWeights

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}

/-- The actual native strips are nonstationary for every retained
correction once the neck is sufficiently long. -/
theorem TrineHeightGluingInverseFamily.eventually_nativeStrip_nonstationary
    {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
    (I : TrineHeightGluingInverseFamily L R ψ B) (hδ : 0 < δ)
    {rate K ρ : ℝ} (hRate : 0 < rate) :
    ∀ᶠ ℓ : ℝ in atTop,
      ∀ C : TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ,
        (C.nativeStrip hδ).Nonstationary := by
  filter_upwards [I.eventually_recovery_nonstationary hδ.le hRate (K := K) (ρ := ρ)]
    with ℓ hℓ C
  exact hℓ C (C.nativeStrip hδ) rfl

/-- Integral class addition holds for the constructed native strip and
the two original component representatives. -/
theorem TrineHeightIsolatedPairSplice.eventually_nativeStrip_class_eq_add
    (S : TrineHeightIsolatedPairSplice L R)
    (I : TrineHeightGluingInverseFamily L R S.chart S.planes)
    (hδ : 0 < δ) (rate K ρ : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop,
      ∀ C : TrineHeightGluingCorrectionData L R S.chart S.planes I rate K ρ ℓ,
        (C.nativeStrip hδ).polygonClass =
          L.representative.polygonClass + R.representative.polygonClass := by
  filter_upwards [S.eventually_polygonClass_eq_add_of_map_eq I hδ.le rate K ρ] with ℓ hℓ C
  exact hℓ C (C.nativeStrip hδ) rfl

/-- The original quotient coefficients multiply on the actual native
strip. The coefficient field and character are unchanged. -/
theorem TrineHeightIsolatedPairSplice.eventually_nativeStrip_weight_eq_mul
    (S : TrineHeightIsolatedPairSplice L R)
    (I : TrineHeightGluingInverseFamily L R S.chart S.planes)
    (hδ : 0 < δ) (rate K ρ : ℝ)
    {𝕜 : Type} [Field 𝕜] (lambda : Fin 3 → 𝕜ˣ) :
    ∀ᶠ ℓ : ℝ in atTop,
      ∀ C : TrineHeightGluingCorrectionData L R S.chart S.planes I rate K ρ ℓ,
        nativeStripWeight lambda (nativeLabelStrip (C.nativeStrip hδ)) =
          trineModuliWeight lambda q₀.val * trineModuliWeight lambda q₁.val := by
  filter_upwards [S.eventually_nativeStripWeight_eq_mul_of_map_eq I hδ.le rate K ρ lambda]
    with ℓ hℓ C
  exact hℓ C (C.nativeStrip hδ) rfl

/-- Exact physical energy addition for the constructed native strip.
Finite energy has already been proved by the native constructor. -/
theorem TrineHeightIsolatedPairSplice.eventually_nativeStrip_energy_eq_add
    (S : TrineHeightIsolatedPairSplice L R)
    (I : TrineHeightGluingInverseFamily L R S.chart S.planes)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hδ : 0 < δ) (rate K ρ : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop,
      ∀ C : TrineHeightGluingCorrectionData L R S.chart S.planes I rate K ρ ℓ,
        (C.nativeStrip hδ).energy = q₀.val.energy + q₁.val.energy := by
  filter_upwards [S.eventually_recovery_energy_eq_add I ε hε hπ hH hδ.le rate K ρ]
    with ℓ hℓ C
  exact hℓ C (C.nativeStrip hδ) rfl

/-- One before-datum cap gives the actual index-two native phase and
quotient charts and exact energy addition on every retained correction.
There is no native-recovery existence premise. -/
theorem exists_trineHeight_family_uniform_nativeCorrectionIndex
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ) (hδ : 0 < δ), δ < κ →
      (∀ (a b : HamiltonianChord D globalTrine globalEquators) (g : Strip D a b),
        g.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity g δ)) →
      TrineSpatialFiniteChainIndexAdditivity D δ →
      ∀ {input middle output : HamiltonianChord D globalTrine globalEquators}
        {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
        (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
        (S : TrineHeightIsolatedPairSplice L R)
        (I : TrineHeightGluingInverseFamily L R S.chart S.planes)
        {rate K ρ : ℝ}, 0 < rate →
        ∀ᶠ ℓ : ℝ in atTop,
          ∀ C : TrineHeightGluingCorrectionData L R S.chart S.planes I rate K ρ ℓ,
            Nonempty (TrineSpatialGluingNativePhaseData (C.nativeStrip hδ) δ) ∧
            Nonempty (TrineSpatialGluingNativeQuotientData (C.nativeStrip hδ) δ) ∧
            Nonempty (TrineSpatialGluingNativeCurveData (C.nativeStrip hδ) δ) ∧
            (C.nativeStrip hδ).energy = q₀.val.energy + q₁.val.energy := by
  obtain ⟨κ, hκ, hNative⟩ := exists_trineHeight_family_uniform_recoveryNativeIndex ε hε hπ
  refine ⟨κ, hκ,
    fun D hH hRound δ hδ hδκ hRegular hAdd input middle output q₀ q₁ L R S I rate K ρ hRate ↦ ?_⟩
  filter_upwards [hNative D hH hRound δ hδ hδκ hRegular hAdd L R S I hRate]
    with ℓ hℓ C
  obtain ⟨hPhase, hQuotient, hEnergy⟩ := hℓ C (C.nativeStrip hδ) rfl
  obtain ⟨Q⟩ := hQuotient
  obtain ⟨curve, _⟩ := Q.exists_curveData
  exact ⟨hPhase, ⟨Q⟩, ⟨curve⟩, hEnergy⟩

end JainFirst.Pairwise.TrineAmbient

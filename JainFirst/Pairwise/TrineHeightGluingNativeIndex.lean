module

public import JainFirst.Pairwise.TrineSpatialGluingNativeIndexPhase
public import JainFirst.Pairwise.TrineSpatialGluingNativeIndexQuotient
public import JainFirst.Pairwise.TrineHeightGluingClass
public import JainFirst.Pairwise.TrineHeightGluingNonstationary
import all JainFirst.Floer.Strip

/-!
# Native index and energy of exact corrected-strip recoveries

For sufficiently long necks the actual completed correction already has
the original pair class and is nonstationary. Consequently every exact
smooth-strip recovery has native index two, exact original energy sum,
and an actual quotient chart with one-dimensional sliced kernel. This
module does not assume or construct the existence of a smooth recovery.
-/

public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ : ℝ}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}

/-- The actual sufficiently long-neck corrections have exactly the
sum of the original quotient energies under every exact smooth-strip
recovery. Class addition is derived from the physical radial homotopy. -/
theorem TrineHeightIsolatedPairSplice.eventually_recovery_energy_eq_add
    (S : TrineHeightIsolatedPairSplice L R)
    (I : TrineHeightGluingInverseFamily L R S.chart S.planes)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hδ : 0 ≤ δ) (rate K ρ : ℝ) :
    ∀ᶠ ℓ : ℝ in atTop,
      ∀ C : TrineHeightGluingCorrectionData L R S.chart S.planes I rate K ρ ℓ,
      ∀ g : Strip D input output, g.map = C.physicalMap →
        g.energy = q₀.val.energy + q₁.val.energy := by
  filter_upwards [S.eventually_polygonClass_eq_add_of_map_eq I hδ rate K ρ]
    with ℓ hClass C g hg
  exact trineHeight_energy_add_original_quotients_of_class ε hε hπ hH L R g (hClass C g hg)

/-- One before-datum cap constructs both the normalized physical phase
and the realized native quotient chart from the original pair class. -/
theorem exists_trineHeight_family_uniform_gluingNativeIndexAcceptance
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (a b : HamiltonianChord D globalTrine globalEquators) (g : Strip D a b),
        g.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity g δ)) →
      TrineSpatialFiniteChainIndexAdditivity D δ →
      ∀ {input middle output : HamiltonianChord D globalTrine globalEquators}
        {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
        (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
        (g : Strip D input output), g.Nonstationary →
        g.polygonClass = L.representative.polygonClass + R.representative.polygonClass →
        Nonempty (TrineSpatialGluingNativePhaseData g δ) ∧
          Nonempty (TrineSpatialGluingNativeQuotientData g δ) := by
  obtain ⟨κP, hκP, hPhase⟩ := exists_trineHeight_family_uniform_gluingNativeIndexPhase ε hε hπ
  obtain ⟨κQ, hκQ, hQuotient⟩ := exists_trineHeight_family_uniform_gluingNativeIndexQuotient ε hε hπ
  refine ⟨min κP κQ, lt_min hκP hκQ,
    fun D hH hRound δ hδ hδκ hRegular hAdd input middle output q₀ q₁ L R g hg hClass ↦ ?_⟩
  exact ⟨hPhase D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _)) hRegular hAdd L R g hg hClass,
    hQuotient D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _)) hRegular hAdd L R g hg hClass⟩

/-- Every exact recovery of the sufficiently long-neck physical
correction has the actual native index-two and phase data, a realized
native quotient chart of sliced index one, and exact original energy
addition. Nonstationarity and class addition are conclusions of the
existing physical construction, not premises about the recovery. -/
theorem exists_trineHeight_family_uniform_recoveryNativeIndex
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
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
          ∀ g : Strip D input output, g.map = C.physicalMap →
            Nonempty (TrineSpatialGluingNativePhaseData g δ) ∧
            Nonempty (TrineSpatialGluingNativeQuotientData g δ) ∧
            g.energy = q₀.val.energy + q₁.val.energy := by
  obtain ⟨κ, hκ, hNative⟩ := exists_trineHeight_family_uniform_gluingNativeIndexAcceptance ε hε hπ
  refine ⟨κ, hκ,
    fun D hH hRound δ hδ hδκ hRegular hAdd input middle output q₀ q₁ L R S I rate K ρ hRate ↦ ?_⟩
  filter_upwards [I.eventually_recovery_nonstationary hδ.le hRate (K := K) (ρ := ρ),
    S.eventually_polygonClass_eq_add_of_map_eq I hδ.le rate K ρ] with ℓ hN hClass C g hg
  have hSum := hClass C g hg
  obtain ⟨hPhase, hQuotient⟩ := hNative D hH hRound δ hδ hδκ hRegular hAdd L R g (hN C g hg) hSum
  exact ⟨hPhase, hQuotient, trineHeight_energy_add_original_quotients_of_class ε hε hπ hH L R g hSum⟩

end JainFirst.Pairwise.TrineAmbient

module

public import JainFirst.Pairwise.NativeTrineCorrectionFinite
public import JainFirst.Pairwise.TrineKleinHilbertHeightSourceGluing

/-!
# Actual native gluing on the same selected symmetric datum

The existing accepted family is selected once. Every one of its original
correction packets is recovered as a genuine smooth finite-energy strip,
with the identical compactified physical map. Its original datum, positive
weight, rate, source data, entire broken-pair carrier and numerical bounds
are retained. Native index, quotient charts, local real curves, integral
classes, coefficients and physical energies now concern these constructed
strips. The final geometric matrix-square premise is not removed.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTorusWeights NativeTrineWeights
open JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One accepted datum supports actual smooth finite-energy gluing strips
on its complete original broken-pair carrier. Every previous acceptance,
source identification and correction is retained. The geometric matrix
square remains an explicit premise of the separate vertex-count implication. -/
theorem exists_trineKleinHilbertHeight_accepted_whole_actualNativeGluing
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
            (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap ∧
          PairIndexParityAcceptance (F.data a) (trineArcBrane false) (trineArcBrane true) 4 δ
            (trineHeightChordDegree ε hε hπ (F.height a)) ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
          TrineHeightIsolatedRegularity (D := F.data a) δ ∧
          TrineSpatialFiniteChainIndexAdditivity (F.data a) δ ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators),
            Finite (IsolatedStrip input output)) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            Finite (IsolatedStrip input output)) ∧
          (∀ (other bit : Bool)
            (q : IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, bit))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, bit))),
              q.val.energy = Real.pi) ∧
          (∀ (other b c : Bool),
            Finite (IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, b))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, c)))) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            IsolatedStrip input output →
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
                trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
          (∃ A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate,
            ∃ g : ∀ (b : TrineHeightBrokenConfigurations (F.data a)) (ℓ : ℝ),
              A.neck ≤ ℓ → Strip (F.data a) b.1 b.2.1,
              (∀ b ℓ (hℓ : A.neck ≤ ℓ),
                (g b ℓ hℓ).map = (A.corrections b ℓ hℓ).physicalMap) ∧
              (∀ b ℓ (hℓ : A.neck ≤ ℓ),
                (g b ℓ hℓ).Nonstationary ∧
                (g b ℓ hℓ).polygonClass =
                  (A.branches b).left.representative.polygonClass +
                    (A.branches b).right.representative.polygonClass ∧
                Nonempty (TrineSpatialGluingNativePhaseData (g b ℓ hℓ) δ) ∧
                Nonempty (TrineSpatialGluingNativeQuotientData (g b ℓ hℓ) δ) ∧
                Nonempty (TrineSpatialGluingNativeCurveData (g b ℓ hℓ) δ) ∧
                (g b ℓ hℓ).energy = b.2.2.2.1.val.energy + b.2.2.2.2.val.energy) ∧
              (∀ (𝕜 : Type) [Field 𝕜] (lambda : Fin 3 → 𝕜ˣ)
                b ℓ (hℓ : A.neck ≤ ℓ),
                nativeStripWeight lambda (nativeLabelStrip (g b ℓ hℓ)) =
                  trineModuliWeight lambda b.2.2.2.1.val *
                    trineModuliWeight lambda b.2.2.2.2.val)) ∧
          ∃ (rigid : ∀ (input output : HamiltonianChord (F.data a)
              (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)),
            letI := rigid
            ∀ (K : Type) [Field K] [CharP K 2] (lambda : Fin 3 → Kˣ) (σ : K ≃+* K),
              (∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) →
              nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda *
                nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda = 0 →
              ∀ (input output : HamiltonianChord (F.data a)
                  (nativeLabels false) (nativeLabels true)),
                (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  obtain ⟨rate, hRate, δ, hδ, hSmall, F, a, gap, hPair, hParity, hRegular, hIsolated,
      hAdd, hFinite, hNativeFinite, hEnergy, hCross, hDegree, ⟨A⟩, hVertex⟩ :=
    exists_trineKleinHilbertHeight_accepted_whole_sourceGluing ε hε hπ hβ
  refine ⟨rate, hRate, δ, hδ, hSmall, F, a, gap, hPair, hParity, hRegular, hIsolated,
    hAdd, hFinite, hNativeFinite, hEnergy, hCross, hDegree, ?_, hVertex⟩
  refine ⟨A, fun b ℓ hℓ ↦ A.toTrineHeightGluingFiniteFamilyData.recoveredStrip hδ b ℓ hℓ,
    fun _ _ _ ↦ rfl, ?_, ?_⟩
  · intro b ℓ hℓ
    obtain ⟨hPhase, hQuotient, hEnergyAdd⟩ :=
      A.toTrineHeightNativeGluingFiniteFamilyData.recoveredStrip_native hδ b ℓ hℓ
    exact ⟨A.toTrineHeightNativeGluingFiniteFamilyData.recoveredStrip_nonstationary hδ b ℓ hℓ,
      A.toTrineHeightClassGluingFiniteFamilyData.recoveredStrip_class hδ b ℓ hℓ,
      hPhase, hQuotient,
      A.toTrineHeightNativeCurveGluingFiniteFamilyData.recoveredStrip_curve hδ b ℓ hℓ,
      hEnergyAdd⟩
  · intro 𝕜 _ lambda b ℓ hℓ
    exact A.toTrineHeightClassGluingFiniteFamilyData.recoveredStrip_weight hδ lambda b ℓ hℓ

end JainFirst.Pairwise.TrineAmbient

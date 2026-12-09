module

public import JainFirst.Pairwise.TrineHeightGluingCorrectedFamily
public import JainFirst.Pairwise.TrineKleinHilbertHeightWholeFibreFinite
public import JainFirst.Pairwise.TrineHeightFamilyParity
public import JainFirst.Pairwise.NativeHeightFiniteVertex
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual weak gluing for one accepted symmetric finite datum

The accepted datum, positive weight, finite original fibres, and actual
weak corrections are selected together. The weight may lie below any
prescribed positive cap and is unchanged throughout the gluing family.
The finite vertex implication uses the same datum and actual finite
carriers; its geometric square-zero premise remains explicit.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTorusWeights NativeTrineWeights
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One actual symmetric selected datum has native pair acceptance,
finite whole original fibres and weak gluing corrections for every
original isolated pair, at one unchanged arbitrarily small positive
weight. Regularity and local analytic inputs are all produced. Finite
vertex cancellation retains its explicit geometric square-zero premise. -/
theorem exists_trineKleinHilbertHeight_accepted_whole_finite_weakCorrections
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
          (∀ (input middle output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (q₀ : IsolatedStrip middle output) (q₁ : IsolatedStrip input middle),
            ∃ (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
              (S₀ : TrineHeightIsolatedPairSplice L R)
              (I : TrineHeightGluingInverseFamily L R S₀.chart S₀.planes),
              L.directional_radius = δ ∧ R.directional_radius = δ ∧
              ∃ K > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
                Nonempty (TrineHeightGluingCorrectionData L R S₀.chart S₀.planes I rate K ρ ℓ)) ∧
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
  classical
  obtain ⟨κ₀,hκ₀,rate,hRate,hCorrection⟩ :=
    exists_trineHeight_family_uniform_isolatedPairWeakCorrection ε hε hπ
  obtain ⟨κ₁,hκ₁,hDegree⟩ := exists_prescribedHeight_family_uniform_isolated_parity ε hε hπ
  obtain ⟨δ,hδ,hSmall,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
      hNativeFinite,hEnergy,hCross⟩ :=
    exists_trineKleinHilbertHeight_accepted_whole_finite ε hε hπ (lt_min hβ (lt_min hκ₀ hκ₁))
  have hδAll := hSmall.trans_le (min_le_right β (min κ₀ κ₁))
  have hNativeDegree := nativeHeightIsolated_parity_of_global
    (trineHeightChordDegree ε hε hπ (F.height a))
    (hDegree (F.data a) (F.height a) (F.roundEnds a) δ hδ
      (hδAll.trans_le (min_le_right _ _)) hIsolated)
  refine ⟨rate,hRate,δ,hδ,hSmall.trans_le (min_le_left _ _),F,a,gap,
    hPair,hParity,hRegular,hIsolated,hAdd,hFinite,hNativeFinite,hEnergy,hCross,hNativeDegree,?_,?_⟩
  · exact hCorrection (F.data a) (F.height a) (F.roundEnds a) δ hδ
      (hδAll.trans_le (min_le_left _ _)) hRegular
  · let rigid (input output : HamiltonianChord (F.data a)
        (nativeLabels false) (nativeLabels true)) : Fintype (IsolatedStrip input output) :=
      @Fintype.ofFinite _ (hNativeFinite input output)
    refine ⟨rigid,?_⟩
    let := rigid
    intro K _ _ lambda σ hσ hSquare input output
    exact nativeHeightFinite_count_eq_zero ε (F.data a) (F.height a)
      (F.antipode a) (F.swap a) hε hπ hNativeDegree lambda σ hσ hSquare input output

end JainFirst.Pairwise.TrineAmbient

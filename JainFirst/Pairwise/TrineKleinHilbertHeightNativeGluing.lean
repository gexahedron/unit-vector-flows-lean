module

public import JainFirst.Pairwise.TrineHeightGluingNativeFinite
public import JainFirst.Pairwise.TrineKleinHilbertHeightUniformGluing
public import JainFirst.Pairwise.TrineKleinHilbertHeightGluingCorrection
public import JainFirst.Pairwise.TrineKleinHilbertHeightWholeFibreFinite
public import JainFirst.Pairwise.TrineHeightFamilyParity
public import JainFirst.Pairwise.NativeHeightFiniteVertex
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Native recovery consequences on the same accepted finite gluing family

The weight is chosen once, below both the original requested cap and the
before-datum native phase/index cap. The resulting accepted datum retains
its entire finite broken-pair family, regular corrections and class data.
Every exact smooth recovery has native index two, a normalized physical
translation phase, an actual quotient chart of sliced index one, and the
sum of the original component energies. Compact escape is attached to
this same family. Smooth recovery existence remains a separate theorem.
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

/-- The selected datum, weight and whole finite carrier support both the
actual corrected-state construction and all native recovery consequences.
The geometric matrix-square-zero premise remains explicit. -/
theorem exists_trineKleinHilbertHeight_accepted_whole_nativeGluing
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
          Nonempty (TrineHeightNativeGluingFiniteFamilyData (F.data a) δ rate) ∧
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
  obtain ⟨κ,hκ,hNative⟩ := exists_trineHeight_family_uniform_gluingNativeIndexAcceptance ε hε hπ
  obtain ⟨rate,hRate,δ,hδ,hSmall,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
      hNativeFinite,hEnergy,hCross,hDegree,hFamily,hVertex⟩ :=
    exists_trineKleinHilbertHeight_accepted_whole_uniformGluing ε hε hπ (lt_min hβ hκ)
  let : Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    trineHeightBrokenConfigurations_finite hFinite
  obtain ⟨A⟩ := hFamily
  have hNativeFamily : Nonempty (TrineHeightNativeGluingFiniteFamilyData (F.data a) δ rate) := by
    apply exists_trineHeightNativeGluingFiniteFamilyData A ε hε hπ (F.height a) hRate
    intro input middle output q₀ q₁ L R g hg hClass
    exact hNative (F.data a) (F.height a) (F.roundEnds a) δ hδ
      (hSmall.trans_le (min_le_right β κ)) hRegular hAdd L R g hg hClass
  exact ⟨rate,hRate,δ,hδ,hSmall.trans_le (min_le_left β κ),F,a,gap,hPair,hParity,
    hRegular,hIsolated,hAdd,hFinite,hNativeFinite,hEnergy,hCross,hDegree,hNativeFamily,hVertex⟩

end JainFirst.Pairwise.TrineAmbient

module

public import JainFirst.Pairwise.TrineHeightGluingSplicedFinite
public import JainFirst.Pairwise.TrineKleinHilbertHeightNativeCurve
public import JainFirst.Pairwise.TrineKleinHilbertHeightNativeGluing
public import JainFirst.Pairwise.TrineKleinHilbertHeightUniformGluing
public import JainFirst.Pairwise.TrineKleinHilbertHeightGluingCorrection
public import JainFirst.Pairwise.TrineKleinHilbertHeightWholeFibreFinite
public import JainFirst.Pairwise.TrineHeightFamilyParity
public import JainFirst.Pairwise.NativeHeightFiniteVertex
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Source parameter data for the same accepted finite gluing family

The accepted datum, original positive weight and exact finite family are
retained. The same family carries continuous local identifications of its full
weighted sources and smooth original offsets on one common further neck
ray, in addition to the native real-coordinate curves.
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
theorem exists_trineKleinHilbertHeight_accepted_whole_sourceGluing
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
          Nonempty (TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate) ∧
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
  obtain ⟨rate,hRate,δ,hδ,hSmall,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
      hNativeFinite,hEnergy,hCross,hDegree,⟨A⟩,hVertex⟩ :=
    exists_trineKleinHilbertHeight_accepted_whole_nativeCurves ε hε hπ hβ
  let : Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    trineHeightBrokenConfigurations_finite hFinite
  obtain ⟨S,_⟩ := A.exists_sourceData ε hε hπ (F.height a) (F.roundEnds a)
  exact ⟨rate,hRate,δ,hδ,hSmall,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
    hNativeFinite,hEnergy,hCross,hDegree,⟨S⟩,hVertex⟩

end JainFirst.Pairwise.TrineAmbient

module

public import JainFirst.Pairwise.TrineHeightWholeFibreFinite
public import JainFirst.Pairwise.TrineKleinHilbertHeightAcceptedIndexData
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Constructed finite native vertex counts

A symmetric accepted datum and the finite types of all its actual isolated
native fibres are constructed together. The original finite vertex
cancellation then needs only its geometric square identity and the stated
coefficient symmetry; whole-fibre finiteness is no longer an input.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis
open NativeTorusWeights NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Actual regular selection constructs every finite native count carrier.
The remaining geometric premise of vertex cancellation is the square-zero
identity for the same selected datum and its original finite matrix. -/
theorem exists_trineKleinHilbertHeight_accepted_constructed_finite_vertex
    {K : Type} [Field K] [CharP K 2]
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ δ > (0 : ℝ), δ < β ∧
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
          ∃ (rigid : ∀ (input output : HamiltonianChord (F.data a)
              (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)),
            letI := rigid
            ∀ (lambda : Fin 3 → Kˣ) (σ : K ≃+* K),
              (∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) →
              nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda *
                nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda = 0 →
              ∀ (input output : HamiltonianChord (F.data a)
                  (nativeLabels false) (nativeLabels true)),
                (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  classical
  obtain ⟨κ, hκ, hWhole⟩ := exists_nativeHeight_family_uniform_isolated_finite ε hε hπ
  obtain ⟨δ, hδ, hSmall, F, a, gap, hPair, hParity, hRegular, hIsolated,
      _, _, _, _, hCount⟩ :=
    exists_trineKleinHilbertHeight_accepted_positiveIndex_finite_vertex (K := K)
      ε hε hπ (lt_min hβ hκ)
  have hFinite := hWhole (F.data a) (F.height a) (F.roundEnds a) δ hδ
    (hSmall.trans_le (min_le_right _ _)) hRegular
  let rigid (input output : HamiltonianChord (F.data a)
      (nativeLabels false) (nativeLabels true)) : Fintype (IsolatedStrip input output) :=
    @Fintype.ofFinite _ (hFinite input output)
  exact ⟨δ, hδ, hSmall.trans_le (min_le_left _ _), F, a, gap,
    hPair, hParity, hRegular, hIsolated, rigid, hCount rigid⟩

end JainFirst.Pairwise.TrineAmbient

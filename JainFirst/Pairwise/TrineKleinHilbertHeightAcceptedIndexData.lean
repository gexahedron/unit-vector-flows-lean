module

public import JainFirst.Pairwise.TrineKleinHilbertHeightAcceptedFiniteVertex
public import JainFirst.Pairwise.TrineKleinHilbertHeightIndexPositive
public import JainFirst.Pairwise.TrineHeightEnergyGap
public import JainFirst.Pairwise.NativeHeightFiniteVertex
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# One accepted datum for compactness and finite vertex counts

One symmetric first-height datum carries the original native acceptance
predicates, stationary invertibility, positive actual indices and a
positive energy gap. The original finite vertex cancellation uses this
same datum and weight. Whole-fibre finiteness and the geometric square
identity remain explicit inputs to the count conclusion.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis
open NativeTorusWeights NativeTrineWeights
open JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Native acceptance, compactness inputs and the finite vertex implication
use one selected datum and one arbitrarily small positive weight.
Actual positive index witnesses are constructed for every nonstationary
strip; the energy gap is uniform over all strips of this fixed datum. -/
theorem exists_trineKleinHilbertHeight_accepted_positiveIndex_finite_vertex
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
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output), ¬u.Nonstationary →
            ∃ c : StripSectionChart (F.data a) input output 4 δ,
              c.SectionRealized (F.data a) input output (trineArcBrane false) (trineArcBrane true) ∧
              0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
              HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
              (fderiv ℝ c.sectionMap 0).IsInvertible ∧
              (fderiv ℝ c.sectionMap 0).IsFredholm ∧
              Surjective (fderiv ℝ c.sectionMap 0) ∧ (fderiv ℝ c.sectionMap 0).index = 0) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            (∀ _q : IsolatedStrip input output,
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
                trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
            (∀ q r : IsolatedStrip input output,
              q.val.energy = r.val.energy ∧ nativeIsolatedDegree q = nativeIsolatedDegree r) ∧
            ((∀ bound : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ bound}.Finite) →
              Finite (IsolatedStrip input output))) ∧
          (∃ energyGap > (0 : ℝ),
            ∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
              (u : Strip (F.data a) input output), u.Nonstationary → energyGap ≤ u.energy) ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output), u.Nonstationary →
            (∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
              (∀ i, SphereStripCertifiedTails
                (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
              ∃ n : ℤ, TrineSpatialSectionHasIndex u T δ n ∧ 1 ≤ n) ∧
            ∀ (T : StripProductTransport (trineSpatialIndexedMap u.map)) (n : ℤ),
              TrineSpatialSectionHasIndex u T δ n → 1 ≤ n) ∧
          ∀ (rigid : ∀ (input output : HamiltonianChord (F.data a)
              (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)),
            letI := rigid
            ∀ (lambda : Fin 3 → Kˣ) (σ : K ≃+* K),
              (∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) →
              nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda *
                nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda = 0 →
              ∀ (input output : HamiltonianChord (F.data a)
                  (nativeLabels false) (nativeLabels true)),
                (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  obtain ⟨κ, hκ, hIndex⟩ :=
    exists_trineHeight_family_uniform_actualPositiveIndex_of_regular ε hε hπ
  obtain ⟨δ, hδ, hδSmall, F, a, gap, hPair, hParity, hRegular, hIsolated,
      hStationary, hFibres, hCount⟩ :=
    exists_trineKleinHilbertHeight_pairAcceptance_with_finite_vertex (K := K)
      ε hε hπ (lt_min hβ hκ)
  have hEnergy := exists_prescribedHeight_nonstationary_energy_gap
    ε (F.data a) (F.height a) hε hπ
  refine ⟨δ, hδ, hδSmall.trans_le (min_le_left _ _), F, a, gap,
    hPair, hParity, hRegular, hIsolated, hStationary, hFibres, hEnergy, ?_, hCount⟩
  intro input output u hu
  obtain ⟨r⟩ := hRegular input output u hu
  exact hIndex (F.data a) (F.height a) (F.roundEnds a) δ hδ
    (hδSmall.trans_le (min_le_right _ _)) input output u hu r

end JainFirst.Pairwise.TrineAmbient

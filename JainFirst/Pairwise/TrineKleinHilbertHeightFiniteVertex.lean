module

public import JainFirst.Pairwise.NativeHeightFiniteVertex
public import JainFirst.Pairwise.TrineKleinHilbertHeightStationary
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Finite vertex cancellation for a selected actual regular datum

The family and its regular parameter are chosen before the coefficient
units. Opposite-degree support is supplied by the actual regularity
selection. Whole-fibre finiteness and the geometric square identity are
the remaining inputs to the finite-count conclusion.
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
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One actual symmetric regular datum has vanishing native finite counts
for every compatible coefficient system whenever its whole isolated
fibres are finite and its geometric differential squares to zero. -/
theorem exists_trineKleinHilbertHeight_regularData_with_finite_vertex
    {K : Type} [Field K] [CharP K 2]
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ δ > (0 : ℝ), ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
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
      (∀ (input output : HamiltonianChord (F.data a)
          (nativeLabels false) (nativeLabels true)),
        (∀ q r : IsolatedStrip input output,
          q.val.energy = r.val.energy ∧ nativeIsolatedDegree q = nativeIsolatedDegree r) ∧
        ((∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite) →
          Finite (IsolatedStrip input output))) ∧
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
  obtain ⟨δ, hδ, F, a, hRegular, hIsolated, hStationary, hFibres⟩ :=
    exists_trineKleinHilbertHeight_regularData_with_stationary ε hε hπ
  refine ⟨δ, hδ, F, a, hRegular, hIsolated, hStationary,
    fun input output ↦ (hFibres input output).2, ?_⟩
  intro rigid
  let := rigid
  intro lambda σ hσ hSquare input output
  exact nativeHeightFinite_count_eq_zero ε (F.data a) (F.height a)
    (F.antipode a) (F.swap a) hε hπ
    (fun input output ↦ (hFibres input output).1) lambda σ hσ hSquare input output

end JainFirst.Pairwise.TrineAmbient

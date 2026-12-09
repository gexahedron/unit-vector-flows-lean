module

public import JainFirst.Floer.V5_1.PinnedNorms
public import JainFirst.Floer.V5.Native.FredholmGrading
public import JainFirst.PolygonFredholmCappingCore
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.PinnedNorms
import all JainFirst.PolygonFredholmCapping

/-!
# Native V5.1 Fredholm and grading consequences of actual capping

All operators below are derivatives of V5.1's native CR/flow section. The integer
quotient index subtracts its actual gauge dimension: three per disc component and
one for a pure trajectory. No single-disc correction is imposed on a general tree.

A capping family covers the interior marked-coordinate representatives required by
V5.1. Orbit coverage is a separate premise, so no geometric orbit is discarded.
The family contains bounded coordinate data only. Its compact comparison and
its identification with the native derivative remain separate hypotheses. The native
nonlinear realization supplies density and differentiability, so identification can
be checked on that chart's smooth core. Full norm realization remains an explicit
input, including the growing weighted W1,4 and L4 norms fixed by V5.1.

The grading criterion retains the endpoint determinant parity. It is an equivalence,
so it records exactly the geometric normalization still needed for `IndexGrading`.
No construction of capping coordinates or of native nonlinear charts is asserted.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold NNReal unitInterval

namespace JainFirst.Floer.V5_1

open V5

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- Realization supplies the dense smooth core and differentiability of the native section. -/
theorem NativeOperatorChart.dense_core_differentiableAt
    {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (A : NativeOperatorChart (V := V) (E := E) n X)
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    {u : NativeConfiguration D K φ F n X x z} (hA : A.Realizes D K φ F x z u) :
    Dense (A.core : Set A.source) ∧ DifferentiableAt ℝ A.nonlinear 0 := by
  rcases hA with ⟨U, hU, h0, _, hdense, _, _, _, _, hsmooth, _⟩
  exact ⟨hdense, (hsmooth.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)⟩

/-- Smooth directional first variations identify the derivative on the entire native source. -/
theorem NativeOperatorChart.realizesLinearization_of_core
    {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (A : NativeOperatorChart (V := V) (E := E) n X)
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    {u : NativeConfiguration D K φ F n X x z} (hA : A.Realizes D K φ F x z u)
    {m : ℕ} (C : PolygonFredholm.CappingData (p := 4) (by norm_num) m A.source A.target)
    (hvariation : ∀ b ∈ A.core,
      HasDerivAt (fun t : ℝ ↦ C.targetEquiv (A.nonlinear (t • b)))
        ((C.fixedOperator.coprod C.parameterOperator) (C.sourceEquiv b)) 0) :
    C.RealizesLinearization A.linearization := by
  obtain ⟨hdense, hdiff⟩ := A.dense_core_differentiableAt D K φ F hA
  exact C.realizesLinearization_of_directional_core A.nonlinear hdiff A.core hdense hvariation

/-- Bounded capping coordinates for every positive interior representative and its parameter count.
This is data only; no Fredholm, index, compactness or realization theorem is a component. -/
abbrev NativeCappings (A : NativeAnalyticData D K φ F) :=
  ∀ n X x z (u : NativeConfiguration D K φ F (n + 1) X x z),
    GoodRepresentative D K φ F u →
    Σ m : ℕ, PolygonFredholm.CappingData (p := 4) (by norm_num) m
      (A (n + 1) X x z u).source (A (n + 1) X x z u).target

/-- Actual compact capping proves Fredholmness and the integer native quotient index. -/
theorem native_fredholm_quotientIndex (A : NativeAnalyticData D K φ F)
    {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : NativeConfiguration D K φ F n X x z) {m : ℕ}
    (C : PolygonFredholm.CappingData (p := 4) (by norm_num) m
      (A n X x z u).source (A n X x z u).target)
    (hC : C.CompactComparison) (hD : C.RealizesLinearization (A n X x z u).linearization) :
    (A n X x z u).linearization.IsFredholm ∧
      quotientIndex D K φ F A u = C.viterboIndex + m -
        gaugeDimension n X (rawConfiguration D K φ F n X x z u) := by
  obtain ⟨hfred, hi⟩ := C.isFredholm_index _ hC hD
  exact ⟨hfred, by simp only [quotientIndex, hi]⟩

/-- Full weighted nonlinear realization plus actual capping discharges the Fredholm clause
of V5.1's `FullAnalyticRealization` on exactly those completions. -/
theorem fullAnalyticRealization_of_nativeCapping
    (W : EndWeightData D) (A : NativeAnalyticData D K φ F)
    (C : NativeCappings D K φ F A) (hweights : AdmissibleEndWeights D F W)
    (hcover : HasInteriorRepresentatives D K φ F)
    (hreal : ∀ n X x z (u : NativeConfiguration D K φ F (n + 1) X x z),
      GoodRepresentative D K φ F u → (A (n + 1) X x z u).Realizes D K φ F x z u)
    (hends : ∀ n X x z (u : NativeConfiguration D K φ F (n + 1) X x z),
      GoodRepresentative D K φ F u → PinnedEnds D φ W (A (n + 1) X x z u) x z)
    (hnorms : ∀ n X x z (u : NativeConfiguration D K φ F (n + 1) X x z),
      GoodRepresentative D K φ F u → FullPinnedNorms D φ W (A (n + 1) X x z u) x z)
    (hC : ∀ n X x z u hu, (C n X x z u hu).2.CompactComparison)
    (hvariation : ∀ n X x z u hu, ∀ b ∈ (A (n + 1) X x z u).core,
      HasDerivAt (fun t : ℝ ↦ (C n X x z u hu).2.targetEquiv
        ((A (n + 1) X x z u).nonlinear (t • b)))
        (((C n X x z u hu).2.fixedOperator.coprod (C n X x z u hu).2.parameterOperator)
          ((C n X x z u hu).2.sourceEquiv b)) 0) :
    FullAnalyticRealization D K φ F W A := by
  refine ⟨⟨hweights, hcover, fun n X x z u hu ↦ ?_⟩, hnorms⟩
  have hD := (A (n + 1) X x z u).realizesLinearization_of_core D K φ F
    (hreal n X x z u hu) (C n X x z u hu).2 (hvariation n X x z u hu)
  exact ⟨hreal n X x z u hu, hends n X x z u hu,
    ((C n X x z u hu).2.isFredholm_index _ (hC n X x z u hu) hD).1⟩

/-- The native quotient parity retains the determinant-frame return and the full gauge count. -/
theorem native_quotientIndex_mod_two_of_frame (A : NativeAnalyticData D K φ F)
    {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : NativeConfiguration D K φ F n X x z) {m : ℕ}
    (C : PolygonFredholm.CappingData (p := 4) (by norm_num) m
      (A n X x z u).source (A n X x z u).target)
    (hC : C.CompactComparison) (hD : C.RealizesLinearization (A n X x z u).linearization)
    {L₀ : Submodule ℝ (Fin C.rank → ℂ)}
    (frame : I → (Fin C.rank → ℂ) ≃L[ℂ] (Fin C.rank → ℂ))
    (hframe : Continuous fun t ↦ (frame t : (Fin C.rank → ℂ) →L[ℂ] (Fin C.rank → ℂ)))
    (hplanes : ∀ t, C.boundaryLoop t =
      L₀.map ((frame t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    (quotientIndex D K φ F A u : ZMod 2) =
      C.rank + CornerCap.frameParity frame - (C.capOperator.index : ZMod 2) +
        (m : ZMod 2) -
        (gaugeDimension n X (rawConfiguration D K φ F n X x z u) : ZMod 2) := by
  rw [quotientIndex, Int.cast_sub,
    (C.index_mod_two_of_frame _ hC hD frame hframe hplanes).2]

/-- With actual capping, V5.1 `IndexGrading` is equivalent to the geometric cap/frame law.
All Morse degrees and all positive interior representatives occur in this equivalence. -/
theorem indexGrading_iff_nativeCapping_frames
    (A : NativeAnalyticData D K φ F) (C : NativeCappings D K φ F A)
    (hC : ∀ n X x z u hu, (C n X x z u hu).2.CompactComparison)
    (hD : ∀ n X x z u hu,
      (C n X x z u hu).2.RealizesLinearization (A (n + 1) X x z u).linearization)
    (L₀ : ∀ n X x z u hu, Submodule ℝ (Fin (C n X x z u hu).2.rank → ℂ))
    (frame : ∀ n X x z u hu, I →
      (Fin (C n X x z u hu).2.rank → ℂ) ≃L[ℂ] (Fin (C n X x z u hu).2.rank → ℂ))
    (hframe : ∀ n X x z u hu, Continuous fun t ↦
      (frame n X x z u hu t : (Fin (C n X x z u hu).2.rank → ℂ) →L[ℂ]
        (Fin (C n X x z u hu).2.rank → ℂ)))
    (hplanes : ∀ n X x z u hu t, (C n X x z u hu).2.boundaryLoop t =
      (L₀ n X x z u hu).map
        ((frame n X x z u hu t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) :
    IndexGrading D K φ F A ↔ MorseGrading D ∧
      ∀ n X x z (u : NativeConfiguration D K φ F (n + 1) X x z),
        ∀ hu : GoodRepresentative D K φ F u,
        ((C n X x z u hu).2.rank : ZMod 2) + CornerCap.frameParity (frame n X x z u hu) -
          ((C n X x z u hu).2.capOperator.index : ZMod 2) + (C n X x z u hu).1 -
          (gaugeDimension (n + 1) X
            (rawConfiguration D K φ F (n + 1) X x z u) : ZMod 2) =
          (∑ j, D.degree (X j.castSucc) (X j.succ) (x j)) -
            D.degree (X 0) (X (Fin.last (n + 1))) z + 2 - (n + 1 : ℕ) := by
  have hi n X x z u hu := native_quotientIndex_mod_two_of_frame D K φ F A u
    (C n X x z u hu).2 (hC n X x z u hu) (hD n X x z u hu)
    (frame n X x z u hu) (hframe n X x z u hu) (hplanes n X x z u hu)
  constructor
  · intro h
    refine ⟨h.1, fun n X x z u hu ↦ ?_⟩
    rw [← hi n X x z u hu]
    exact h.2 n X x z u hu
  · intro h
    refine ⟨h.1, fun n X x z u hu ↦ ?_⟩
    rw [hi n X x z u hu]
    exact h.2 n X x z u hu

end JainFirst.Floer.V5_1

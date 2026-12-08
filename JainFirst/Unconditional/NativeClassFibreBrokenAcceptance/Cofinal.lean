module

public import JainFirst.NativeInterface.V2.Gluing
public import JainFirst.Pairwise.NativeBrokenCollarParameterLimit
import all JainFirst.NativeInterface.V2.Gluing
import all JainFirst.NativeInterface.V2.Boundary

/-! The native and quotient parameter criteria both follow from actual
cofinal coverage of arbitrary full-convergent configurations, and the
forward full convergence of literal original collar lifts. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Analysis.NativeCoherentBrokenCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {n : ℕ} {X : Fin (n+1) → O}
  {x : ∀ i : Fin n,D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}
  {B : NativeInterface.RelativeClass L} (b : FullBuilding D J)

local notation "C" => D.Configurations X x z
local notation "P" => D.OneDimensionalPolygons X x z B

/-- Cofinal actual configuration-level coverage yields eventual entry and
both parameter criteria on the same fixed class-fibre chart. -/
theorem original_collar_criteria_of_cofinal_native_cover
    {N : ℝ} (hN : 0 < N) {U : Set P}
    (e : Ioo (0 : ℝ) (1/N) ≃ₜ U) (native : Ioo (0 : ℝ) (1/N) → C)
    (hPoint : ∀ t,moduliPoint D X x z (native t) = (e t).val.val.val)
    (hCover : ∀ seq,FullConverges D J X x z seq b → ∀ R : ℝ,
      ∀ᶠ i in atTop, ∃ t : Ioo (0 : ℝ) (1/N),
        R < (reciprocalNeckHomeomorph hN t).val ∧
        moduliPoint D X x z (native t) = moduliPoint D X x z (seq i))
    (hForward : ∀ a : ℕ → Ioo (0 : ℝ) (1/N),
      Tendsto (fun i ↦ (a i).val) atTop (𝓝 0) → FullConverges D J X x z (native ∘ a) b) :
    (∀ seq,FullConverges D J X x z seq b →
      ∀ᶠ i in atTop, ∃ t : Ioo (0 : ℝ) (1/N),
        moduliPoint D X x z (native t) = moduliPoint D X x z (seq i)) ∧
    (∀ a : ℕ → Ioo (0 : ℝ) (1/N),
      Tendsto (fun i ↦ (a i).val) atTop (𝓝 0) ↔
        oneDimConverges D J X x z B (fun i ↦ (e (a i)).val) b) ∧
    (∀ a : ℕ → Ioo (0 : ℝ) (1/N),
      Tendsto (fun i ↦ (a i).val) atTop (𝓝 0) ↔
        FullConverges D J X x z (native ∘ a) b) := by
  have hInj : Injective (fun t ↦ moduliPoint D X x z (native t)) := by
    intro t t' ht
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact (hPoint t).symm.trans (ht.trans (hPoint t'))
  have hBackward (a : ℕ → Ioo (0 : ℝ) (1/N)) (u : ℕ → C)
      (hu : ∀ i,moduliPoint D X x z (u i) = (e (a i)).val.val.val)
      (hConv : FullConverges D J X x z u b) :
      Tendsto (fun i ↦ (a i).val) atTop (𝓝 0) := by
    apply tendsto_parameter_zero_of_cofinal_neck hN _ hInj a
    intro R
    filter_upwards [hCover u hConv R] with i ⟨t,hR,ht⟩
    exact ⟨t,hR,ht.trans ((hu i).trans (hPoint (a i)).symm)⟩
  refine ⟨?_,?_,?_⟩
  · intro seq hSeq
    filter_upwards [hCover seq hSeq N] with i ⟨t,_,he⟩
    exact ⟨t,he⟩
  · intro a
    refine ⟨fun h ↦ ⟨native ∘ a,fun i ↦ hPoint (a i),hForward a h⟩,?_⟩
    rintro ⟨u,hu,hConv⟩
    exact hBackward a u hu hConv
  · intro a
    exact ⟨hForward a,hBackward a (native ∘ a) (fun i ↦ hPoint (a i))⟩

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.original_collar_criteria_of_cofinal_native_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.original_collar_criteria_of_cofinal_native_cover

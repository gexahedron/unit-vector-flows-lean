module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Bound

/-!
# Equality of the physical ambient fields

Compare the Hamiltonians as functions of the target so that the
Hamiltonian vector fields really agree after changing source coordinates.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

open JainFirst.Pairwise JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.ContinuationData
  NativeRelativeContinuationSection NativeRelativeContinuationSection.Coefficients
  NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => ℝ × ℝ
local notation "Jet(" X ")" => (X × (Point →L[ℝ] X))
local notation "Par(" C ")" => (ℝ × ℝ × (ℝ × C))
local notation "Pos(" F "," C ")" => (ℝ × ℝ × C × Jet(F))

variable {E H M A C : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  (i : M → A) (normalize : A → M) (D : (ℝ × C) → ContinuationData form)

theorem ambient_eq {p p' : Par(C)} {w : Point}
    (hJ : ∀ x : M, (D p.2.2).complexStructure.tangentEndomorphism ((p.1+w.1,w.2),x) =
      (D p'.2.2).complexStructure.tangentEndomorphism ((p'.1+w.1,w.2),x))
    (hH : ∀ x : M, (D p.2.2).hamiltonian ((p.1+w.1,w.2),x) =
      (D p'.2.2).hamiltonian ((p'.1+w.1,w.2),x)) :
    (∀ a : A, (parameterAmbientStructure i normalize D ∘ translateSource) ((p,w),a) =
      (parameterAmbientStructure i normalize D ∘ translateSource) ((p',w),a)) ∧
    (∀ a : A, (parameterAmbientHamiltonian i normalize D ∘ translateSource) ((p,w),a) =
      (parameterAmbientHamiltonian i normalize D ∘ translateSource) ((p',w),a)) := by
  constructor
  · intro a
    simp only [comp_apply,translateSource,parameterAmbientStructure,
      continuationSpatialAmbientStructure,hJ]
  · intro a
    have he : (fun x ↦ (D p.2.2).hamiltonian ((p.1+w.1,w.2),x)) =
        (fun x ↦ (D p'.2.2).hamiltonian ((p'.1+w.1,w.2),x)) := funext hH
    simp only [comp_apply,translateSource,parameterAmbientHamiltonian,
      continuationSpatialAmbientHamiltonian,he]

end JainFirst.Unconditional.HomotopyFibreCoefficient

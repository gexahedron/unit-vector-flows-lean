module

public import JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import all JainFirst.Floer.RoundDiscHamiltonianTransportMarked
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Transport a genuine marked chart within its existing source: only the
physical target, brane and integral relative class are transplanted. -/

public noncomputable section

open Complex Function Manifold Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 100000

variable {E F H K M N X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace X]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]
  {L : Set M} {S : Set N}
  {A : SmoothAlmostComplexStructure I M} {B : SmoothAlmostComplexStructure I' N}
  {β : DiscClass L} {γ : DiscClass S}

variable (φ : M ≃ₘ⟮I, I'⟯ N) (hφ : ∀ x, x ∈ L ↔ φ x ∈ S)
  (hA : A = SmoothAlmostComplexStructure.pullback φ B)
  (hβ : roundDiscHamiltonianTransportClass φ hφ β = γ)

/-- The actual new marked chart is the old chart followed by target transport. -/
def roundDiscHamiltonianTransportMarkedChart (C : OpenPartialHomeomorph X (DiscModuli A 1 β)) :
    OpenPartialHomeomorph X (DiscModuli B 1 γ) :=
  C.trans (roundDiscHamiltonianTransportMarkedHomeomorph φ hφ hA hβ).toOpenPartialHomeomorph

@[simp] theorem roundDiscHamiltonianTransportMarkedChart_source (C : OpenPartialHomeomorph X (DiscModuli A 1 β)) :
    (roundDiscHamiltonianTransportMarkedChart φ hφ hA hβ C).source = C.source := by
  simp [roundDiscHamiltonianTransportMarkedChart]

/-- A normalized physical representative after transport is exactly the
prescribed transplant of the old one; its original source mark is untouched. -/
theorem roundDiscHamiltonianTransportMarkedChart_apply
    (C : OpenPartialHomeomorph X (DiscModuli A 1 β)) {x : X} {m : ℂ → M}
    (u : MarkedDisc A 1 β) (hm : (u.mark 0 : ℂ) = 1)
    (hu : C x = Quotient.mk _ u) (hrep : EqOn u.map.val m closedDisc) :
    ∃ v : MarkedDisc B 1 γ, (v.mark 0 : ℂ) = 1 ∧
      roundDiscHamiltonianTransportMarkedChart φ hφ hA hβ C x = Quotient.mk _ v ∧
        EqOn v.map.val (φ ∘ m) closedDisc := by
  refine ⟨roundDiscHamiltonianTransportMarked φ hφ hA hβ u, hm, ?_, ?_⟩
  · change roundDiscHamiltonianTransportMarkedHomeomorph φ hφ hA hβ (C x) = _
    rw [hu, roundDiscHamiltonianTransportMarkedHomeomorph_mk]
  · exact fun z hz ↦ congrArg φ (hrep hz)

end JainFirst.NativeInterface.V2

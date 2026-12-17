module

public import JainFirst.Native.StripPerturbationWindow

/-! One open time-target window avoiding a finite family of complete traces. -/

public noncomputable section

open Set
open scoped Topology

namespace JainFirst.Floer

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Finite ι]

/-- Finite complete-slice separation supplies a common open neighbourhood
avoiding every companion at every compactified source point. Compactness
includes both chord ends, so no additional tail estimate is needed. -/
theorem exists_compactStrip_companion_window
    (u : C(ChordInterval × ChordInterval, M))
    (v : ι → C(ChordInterval × ChordInterval, M))
    (s t : ChordInterval)
    (hAvoid : ∀ i r, u (s, t) ≠ v i (r, t)) :
    ∃ N : Set (ℝ × M), IsOpen N ∧ ((t : ℝ), u (s, t)) ∈ N ∧
      ∀ i (r q : ChordInterval), ((q : ℝ), v i (r, q)) ∉ N := by
  refine ⟨⋂ i, (compactTimeTargetTrace (v i))ᶜ,
    isOpen_iInter_of_finite (fun i ↦
      (isCompact_compactTimeTargetTrace (v i)).isClosed.isOpen_compl), ?_, ?_⟩
  · simp only [mem_iInter, mem_compl_iff]
    intro i
    rw [mem_compactTimeTargetTrace_iff]
    rintro ⟨r, hr⟩
    exact hAvoid i r hr.symm
  · intro i r q hq
    exact (mem_iInter.mp hq i) ⟨(r, q), rfl⟩

end JainFirst.Floer

module

public import JainFirst.Native.StripShiftQuotientTopology

/-!
# Open neighborhoods of native strip classes

Compactified image containment and evaluation in an open target set are
open conditions on strips. A local classification with an open separator
therefore proves isolation in the existing translation quotient.
-/

@[expose] public noncomputable section

open Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : Floer.StripData form) {L₀ L₁ : Set M}
  (input output : Floer.HamiltonianChord A L₀ L₁)

local notation "N" => Subtype (fun u : Floer.Strip A input output ↦ Floer.Strip.Nonstationary u)

/-- The topology of a native strip controls its full compactified map. -/
theorem continuous_nativeStrip_map : Continuous (fun u : N ↦ u.val.map) := by
  have hm : Continuous (fun u : Floer.Strip A input output ↦ u.map) :=
    continuous_induced_dom
  exact hm.comp continuous_subtype_val

/-- Containment of the entire compactified image in an open set is open. -/
theorem isOpen_nativeStrip_image_subset {U : Set M} (hU : IsOpen U) :
    IsOpen {u : N | ∀ z, u.val.map z ∈ U} := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo
    (X := Floer.ChordInterval × Floer.ChordInterval) isCompact_univ hU).preimage
      (continuous_nativeStrip_map A input output)
  simpa only [Set.preimage_ofPred_eq, Set.MapsTo, Set.mem_univ, forall_const] using h

/-- Evaluation at any fixed point of the compactified strip is continuous. -/
theorem continuous_nativeStrip_eval (z : Floer.ChordInterval × Floer.ChordInterval) :
    Continuous (fun u : N ↦ u.val.map z) :=
  (continuous_eval_const z).comp (continuous_nativeStrip_map A input output)

/-- An open target set gives an open evaluation condition on native strips. -/
theorem isOpen_nativeStrip_eval_mem {V : Set M} (hV : IsOpen V)
    (z : Floer.ChordInterval × Floer.ChordInterval) :
    IsOpen {u : N | u.val.map z ∈ V} :=
  hV.preimage (continuous_nativeStrip_eval A input output z)

/-- A locally exhaustive classification and one open evaluation condition
isolate an actual class in the native translation quotient. -/
theorem isOpen_singleton_stripPoint_of_local_classification
    (u : N) {U V : Set M} (hU : IsOpen U) (hV : IsOpen V)
    (z : Floer.ChordInterval × Floer.ChordInterval)
    (hu : ∀ a, u.val.map a ∈ U) (hz : u.val.map z ∈ V)
    (hclass : ∀ v : N, (∀ a, v.val.map a ∈ U) → v.val.map z ∈ V →
      stripPoint A input output v = stripPoint A input output u) :
    IsOpen ({stripPoint A input output u} : Set (Floer.StripModuli input output)) := by
  let W : Set N := {v | (∀ a, v.val.map a ∈ U) ∧ v.val.map z ∈ V}
  have hW : IsOpen W :=
    (isOpen_nativeStrip_image_subset A input output hU).inter
      (isOpen_nativeStrip_eval_mem A input output hV z)
  have he : stripPoint A input output '' W = {stripPoint A input output u} := by
    apply Set.Subset.antisymm
    · rintro q ⟨v,hv,rfl⟩
      exact Set.mem_singleton_iff.mpr (hclass v hv.1 hv.2)
    · intro q hq
      obtain rfl := Set.mem_singleton_iff.mp hq
      exact ⟨u,⟨hu,hz⟩,rfl⟩
  rw [← he]
  exact isOpenMap_stripPoint A input output W hW

end JainFirst.NativeInterface.V2

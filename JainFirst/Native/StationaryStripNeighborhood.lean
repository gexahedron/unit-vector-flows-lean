module

public import JainFirst.Native.StripOrbitNeighborhood
public import JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.StripTopologyCore

/-! Compactified image containment gives an isolating neighbourhood of the
actual stationary strip whenever local classification excludes moving strips.
No linearized operator or regularity hypothesis enters this criterion. -/

@[expose] public noncomputable section

open Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form) {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Compactified ends identify a longitudinally constant map with its input chord. -/
theorem stationaryStrip_of_not_nonstationary (u : Strip D input output)
    (hu : ¬ u.Nonstationary) : SplitProduct.StationaryStrip D u := by
  have he : u.map = chordStationaryMap D input := by
    apply compactStripMap_ext
    intro s t
    have hconst : (fun r : ℝ ↦ u.map (stripParameter r,t)) =
        fun _ ↦ u.map (stripParameter s,t) := by
      funext r
      exact not_ne_iff.mp (fun h ↦ hu ⟨r,s,t,h⟩)
    have hlim := (u.map.continuous.tendsto (chordFinish,t)).comp
      (stripParameter_tendsto_atTop.prodMk_nhds tendsto_const_nhds)
    change Filter.Tendsto (fun r : ℝ ↦ u.map (stripParameter r,t))
      Filter.atTop (𝓝 (u.map (chordFinish,t))) at hlim
    rw [hconst,u.atInput] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  intro z
  rw [he]
  rfl

/-- Image containment is open in the full parametrized native strip space. -/
theorem isOpen_parametrizedStrip_image_subset {U : Set M} (hU : IsOpen U) :
    IsOpen {u : Strip D input output | ∀ z, u.map z ∈ U} := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo
    (X := ChordInterval × ChordInterval) isCompact_univ hU).preimage
      (show Continuous (fun u : Strip D input output ↦ u.map) from continuous_induced_dom)
  simpa only [Set.preimage_ofPred_eq,Set.MapsTo,Set.mem_univ,forall_const] using h

/-- Local exclusion of moving strips isolates the actual stationary solution. -/
theorem isOpen_stationaryStrip_of_local_exclusion (x : HamiltonianChord D L₀ L₁)
    {U : Set M} (hU : IsOpen U) (hx : ∀ t, x.val t ∈ U)
    (hclass : ∀ u : Strip D x x, (∀ z, u.map z ∈ U) → ¬ u.Nonstationary) :
    IsOpen ({chordStationaryStrip D x} : Set (Strip D x x)) := by
  have he : {u : Strip D x x | ∀ z, u.map z ∈ U} = {chordStationaryStrip D x} := by
    ext u
    constructor
    · intro hu
      exact Set.mem_singleton_iff.mpr (chordStationaryStrip_unique D x u
        (stationaryStrip_of_not_nonstationary D u (hclass u hu)))
    · intro hu
      obtain rfl := Set.mem_singleton_iff.mp hu
      exact fun z ↦ hx z.2
  rw [← he]
  exact isOpen_parametrizedStrip_image_subset D hU

end JainFirst.NativeInterface.V2

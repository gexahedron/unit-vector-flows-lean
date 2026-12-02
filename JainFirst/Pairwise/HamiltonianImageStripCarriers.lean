module

public import JainFirst.Pairwise.HamiltonianImageStripMaps
public import JainFirst.Floer.IsolatedStripCore
public import Mathlib.Topology.Homeomorph.Quotient
import all JainFirst.Pairwise.HamiltonianImageStripMaps
import all JainFirst.Floer.StripTopologyCore

/-!
# Floer strip carriers on the actual moved lower support

Moving a native Hamiltonian strip to the final-time frame and reversing that
operation give mutually inverse native solution maps. They preserve geometric
energy and the compact-open topology, commute with translations, and give
homeomorphisms of actual translation quotients and their isolated carriers.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} (hω : form.IsSymplectic) {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

local notation "h" => hω.isNondegenerate
local notation "P'" => chordFinalFrameData P hω
local notation "x'" => chordFinalFrameChord P hω input
local notation "y'" => chordFinalFrameChord P hω output

/-- The final frame of a physical native strip is a native strip on the
lower time-one image and the original upper support. -/
def chordFinalFrameStrip (u : Strip P input output) : Strip P' x' y' where
  map := chordToFinalMap P h u.map
  atOutput t := by
    rw [chordToFinalMap_apply, u.atOutput, chordFinalFrameChord_apply,
      ← chord_eq_flow_from_final P h output t, chordFlow_trans P h, chordFlow_self]
  atInput t := by
    rw [chordToFinalMap_apply, u.atInput, chordFinalFrameChord_apply,
      ← chord_eq_flow_from_final P h input t, chordFlow_trans P h, chordFlow_self]
  atLower s := by
    rw [chordToFinalMap_apply]
    exact ⟨u.map (s, chordStart), u.atLower s, rfl⟩
  atUpper s := by
    rw [chordToFinalMap_apply]
    change chordFlow P 1 1 (u.map (s, chordFinish)) ∈ L₁
    rw [chordFlow_self]
    exact u.atUpper s
  smooth := chordToFinalMap_smooth P h u.map u.smooth
  equation := by
    intro z hz
    apply (chordFromFinalMap_residual_eq_zero_iff P hω _
      (chordToFinalMap_smooth P h u.map u.smooth) hz).1
    rw [chordFromFinalMap_toFinal]
    exact u.equation z hz
  finiteEnergy := by
    apply u.finiteEnergy.congr
    filter_upwards [openStrip_ae] with z hz
    have he := chordFromFinalMap_density P hω _ (chordToFinalMap_smooth P h u.map u.smooth) hz
    rw [chordFromFinalMap_toFinal] at he
    exact he

/-- Every solution of the ordinary final-frame equation is carried back to
an original native solution, including the correct full chord endpoints. -/
def chordPhysicalFrameStrip (v : Strip P' x' y') : Strip P input output where
  map := chordFromFinalMap P h v.map
  atOutput t := by
    rw [chordFromFinalMap_apply, v.atOutput, chordFinalFrameChord_apply]
    exact chord_eq_flow_from_final P h output t
  atInput t := by
    rw [chordFromFinalMap_apply, v.atInput, chordFinalFrameChord_apply]
    exact chord_eq_flow_from_final P h input t
  atLower s := by
    obtain ⟨p, hp, he⟩ := v.atLower s
    rw [chordFromFinalMap_apply, ← he]
    change chordFlow P 1 0 (chordFlow P 0 1 p) ∈ L₀
    rw [chordFlow_trans P h, chordFlow_self]
    exact hp
  atUpper s := by
    rw [chordFromFinalMap_apply]
    change chordFlow P 1 1 (v.map (s, chordFinish)) ∈ L₁
    rw [chordFlow_self]
    exact v.atUpper s
  smooth := chordFromFinalMap_smooth P h v.map v.smooth
  equation z hz := (chordFromFinalMap_residual_eq_zero_iff P hω v.map v.smooth hz).2
    (v.equation z hz)
  finiteEnergy := by
    apply v.finiteEnergy.congr
    filter_upwards [openStrip_ae] with z hz
    exact (chordFromFinalMap_density P hω v.map v.smooth hz).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [BoundarylessManifold I M] [CompactSpace M] in
theorem hamiltonianImageStrip_ext {L K : Set M} {D : StripData form}
    {x y : HamiltonianChord D L K} {u v : Strip D x y} (hme : u.map = v.map) : u = v := by
  cases u
  cases v
  cases hme
  rfl

/-- The exact forward/inverse comparison is a native solution-space homeomorphism. -/
def chordFinalFrameStripHomeomorph : Strip P input output ≃ₜ Strip P' x' y' where
  toFun := chordFinalFrameStrip hω
  invFun := chordPhysicalFrameStrip hω
  left_inv u := hamiltonianImageStrip_ext (chordFromFinalMap_toFinal P h u.map)
  right_inv v := hamiltonianImageStrip_ext (chordToFinalMap_fromFinal P h v.map)
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (chordFinalMapHomeomorph P h).continuous.comp continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (chordFinalMapHomeomorph P h).symm.continuous.comp continuous_induced_dom

/-- The ordinary and physical strips have exactly the same geometric energy. -/
theorem chordFinalFrameStrip_energy (u : Strip P input output) :
    (chordFinalFrameStrip hω u).energy = u.energy := by
  apply integral_congr_ae
  filter_upwards [openStrip_ae] with z hz
  have he := chordFromFinalMap_density P hω _ (chordToFinalMap_smooth P h u.map u.smooth) hz
  rw [chordFromFinalMap_toFinal] at he
  exact he.symm

private theorem chordFinalFrameStrip_eq_iff (u v : Strip P input output)
    (r s : ChordInterval) (t : ChordInterval) :
    (chordFinalFrameStrip hω u).map (r, t) = (chordFinalFrameStrip hω v).map (s, t) ↔
      u.map (r, t) = v.map (s, t) := by
  change chordFlow P t.val 1 (u.map (r, t)) = chordFlow P t.val 1 (v.map (s, t)) ↔ _
  constructor
  · intro he
    have he' := congrArg (chordFlow P 1 t.val) he
    simpa only [chordFlow_trans P h, chordFlow_self] using he'
  · exact congrArg (chordFlow P t.val 1)

/-- Nonstationarity is preserved and reflected by the final frame. -/
theorem chordFinalFrameStrip_nonstationary_iff (u : Strip P input output) :
    (chordFinalFrameStrip hω u).Nonstationary ↔ u.Nonstationary := by
  unfold Strip.Nonstationary
  exact exists_congr fun s ↦ exists_congr fun r ↦ exists_congr fun t ↦
    not_congr (chordFinalFrameStrip_eq_iff hω u u (stripParameter s) (stripParameter r) t)

/-- The same actual comparison on nonstationary solution spaces. -/
def chordFinalFrameMovingHomeomorph :
    {u : Strip P input output // u.Nonstationary} ≃ₜ {v : Strip P' x' y' // v.Nonstationary} :=
  (chordFinalFrameStripHomeomorph hω).subtype
    (fun u ↦ (chordFinalFrameStrip_nonstationary_iff hω u).symm)

/-- Longitudinal translation is unchanged, with the same translating number. -/
theorem chordFinalFrame_translation_iff (u v : {u : Strip P input output // u.Nonstationary}) :
    (stripTranslation input output).r u v ↔ (stripTranslation x' y').r
      (chordFinalFrameMovingHomeomorph hω u) (chordFinalFrameMovingHomeomorph hω v) := by
  change (∃ a : ℝ, ∀ s t, u.val.map (stripParameter s, t) = v.val.map (stripParameter (s + a), t)) ↔
    (∃ a : ℝ, ∀ s t, (chordFinalFrameStrip hω u.val).map (stripParameter s, t) =
      (chordFinalFrameStrip hω v.val).map (stripParameter (s + a), t))
  exact exists_congr fun a ↦ forall_congr' fun s ↦ forall_congr' fun t ↦
    (chordFinalFrameStrip_eq_iff hω u.val v.val (stripParameter s) (stripParameter (s + a)) t).symm

/-- The exact two native translation-quotient topologies are identified. -/
@[no_expose] def chordFinalFrameModuliHomeomorph : StripModuli input output ≃ₜ StripModuli x' y' := by
  unfold StripModuli
  exact Homeomorph.Quotient.congr (chordFinalFrameMovingHomeomorph hω)
    (chordFinalFrame_translation_iff hω)

/-- The descended comparison sends a native representative to the
corresponding square, not merely to an abstract orbit. -/
@[simp] theorem chordFinalFrameModuliHomeomorph_mk
    (u : {u : Strip P input output // u.Nonstationary}) :
    chordFinalFrameModuliHomeomorph hω (Quotient.mk (stripTranslation input output) u) =
      Quotient.mk (stripTranslation x' y') (chordFinalFrameMovingHomeomorph hω u) :=
  Quotient.congr_mk (chordFinalFrameMovingHomeomorph hω).toEquiv
    (chordFinalFrame_translation_iff hω) u

/-- Isolated points are preserved and reflected through the actual homeomorphism. -/
theorem chordFinalFrame_isolated_iff (q : StripModuli input output) :
    IsOpen ({chordFinalFrameModuliHomeomorph hω q} : Set (StripModuli x' y')) ↔
      IsOpen ({q} : Set (StripModuli input output)) := by
  simpa only [Set.image_singleton] using
    ((chordFinalFrameModuliHomeomorph hω).isOpen_image (s := {q}))

/-- Literal finite rigid carriers, not just abstract sets of the same size, are transported. -/
def chordFinalFrameIsolatedHomeomorph :
    SplitProduct.IsolatedStrip input output ≃ₜ SplitProduct.IsolatedStrip x' y' :=
  (chordFinalFrameModuliHomeomorph hω).subtype (fun q ↦ (chordFinalFrame_isolated_iff hω q).symm)

/-- Finiteness of either native isolated-strip carrier implies the other. -/
theorem chordFinalFrame_finite_isolated_iff :
    Finite (SplitProduct.IsolatedStrip input output) ↔ Finite (SplitProduct.IsolatedStrip x' y') :=
  (chordFinalFrameIsolatedHomeomorph hω).toEquiv.finite_iff

end JainFirst.Floer.V4

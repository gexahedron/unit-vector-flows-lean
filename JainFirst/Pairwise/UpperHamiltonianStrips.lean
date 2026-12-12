module

public import JainFirst.Pairwise.UpperHamiltonianMap
public import JainFirst.Pairwise.HamiltonianImageStripCarriers
import all JainFirst.Pairwise.HamiltonianImageStripCarriers
import all JainFirst.Pairwise.UpperHamiltonianMap
import all JainFirst.Floer.StripTopologyCore

/-! # Transport of full native strips and isolated translation classes -/

public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4.UpperTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (A : StripData form) {P : StripData form} (hω : form.IsSymplectic) {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

local notation "h" => hω.isNondegenerate
local notation "P'" => upperFrameData A P hω
local notation "x'" => upperChordEquiv A P hω input
local notation "y'" => upperChordEquiv A P hω output

/-- Move a physical solution by the specified Hamiltonian isotopy. -/
def upperStrip (u : Strip P input output) : Strip P' x' y' where
  map := forward A h u.map
  atOutput t := by rw [forward_apply, u.atOutput, upperChordEquiv_apply]
  atInput t := by rw [forward_apply, u.atInput, upperChordEquiv_apply]
  atLower s := by
    change chordFlow A 0 0 (u.map (s, chordStart)) ∈ L₀
    rw [chordFlow_self]
    exact u.atLower s
  atUpper s := ⟨u.map (s, chordFinish), u.atUpper s, rfl⟩
  smooth := forward_smooth A h u.map u.smooth
  equation z hz := (forward_equation A P hω u.map u.smooth hz).2 (u.equation z hz)
  finiteEnergy := by
    apply u.finiteEnergy.congr
    filter_upwards [openStrip_ae] with z hz
    exact (forward_density A P hω u.map u.smooth hz).symm

/-- The inverse time map recovers a genuine solution with its original
Hamiltonian, full paths and ordered supports. -/
def lowerStrip (v : Strip P' x' y') : Strip P input output where
  map := backward A h v.map
  atOutput t := by
    rw [backward_apply, v.atOutput, upperChordEquiv_apply, chordFlow_trans A h, chordFlow_self]
  atInput t := by
    rw [backward_apply, v.atInput, upperChordEquiv_apply, chordFlow_trans A h, chordFlow_self]
  atLower s := by
    change chordFlow A 0 0 (v.map (s, chordStart)) ∈ L₀
    rw [chordFlow_self]
    exact v.atLower s
  atUpper s := by
    obtain ⟨p, hp, he⟩ := v.atUpper s
    change chordFlow A 1 0 (v.map (s, chordFinish)) ∈ L₁
    rw [← he, chordFlow_trans A h, chordFlow_self]
    exact hp
  smooth := backward_smooth A h v.map v.smooth
  equation z hz := by
    apply (forward_equation A P hω _ (backward_smooth A h v.map v.smooth) hz).1
    rw [forward_backward]
    exact v.equation z hz
  finiteEnergy := by
    apply v.finiteEnergy.congr
    filter_upwards [openStrip_ae] with z hz
    have he := forward_density A P hω _ (backward_smooth A h v.map v.smooth) hz
    rw [forward_backward] at he
    exact he

def upperStripHomeomorph : Strip P input output ≃ₜ Strip P' x' y' where
  toFun := upperStrip A hω
  invFun := lowerStrip A hω
  left_inv u := hamiltonianImageStrip_ext (backward_forward A h u.map)
  right_inv v := hamiltonianImageStrip_ext (forward_backward A h v.map)
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (continuous_chordFrameMap A h (fun t ↦ (0, t))
      (continuous_const.prodMk continuous_id)).comp continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (continuous_chordFrameMap A h (fun t ↦ (t, 0))
      (continuous_id.prodMk continuous_const)).comp continuous_induced_dom

theorem upperStrip_energy (u : Strip P input output) :
    (upperStrip A hω u).energy = u.energy := by
  apply integral_congr_ae
  filter_upwards [openStrip_ae] with z hz
  exact forward_density A P hω u.map u.smooth hz

private theorem upperStrip_eq_iff (u v : Strip P input output)
    (r s : ChordInterval) (t : ChordInterval) :
    (upperStrip A hω u).map (r, t) = (upperStrip A hω v).map (s, t) ↔
      u.map (r, t) = v.map (s, t) := by
  change chordFlow A 0 t.val (u.map (r, t)) = chordFlow A 0 t.val (v.map (s, t)) ↔ _
  constructor
  · intro he
    have he' := congrArg (chordFlow A t.val 0) he
    simpa only [chordFlow_trans A h, chordFlow_self] using he'
  · exact congrArg (chordFlow A 0 t.val)

/-- Nonstationarity is preserved and reflected by the time maps. -/
theorem upperStrip_nonstationary_iff (u : Strip P input output) :
    (upperStrip A hω u).Nonstationary ↔ u.Nonstationary := by
  unfold Strip.Nonstationary
  exact exists_congr fun s ↦ exists_congr fun r ↦ exists_congr fun t ↦
    not_congr (upperStrip_eq_iff A hω u u (stripParameter s) (stripParameter r) t)

/-- The same actual comparison on nonstationary solution spaces. -/
def upperMovingHomeomorph :
    {u : Strip P input output // u.Nonstationary} ≃ₜ {v : Strip P' x' y' // v.Nonstationary} :=
  (upperStripHomeomorph A hω).subtype
    (fun u ↦ (upperStrip_nonstationary_iff A hω u).symm)

/-- Longitudinal translation is unchanged, with the same translating number. -/
theorem upper_translation_iff (u v : {u : Strip P input output // u.Nonstationary}) :
    (stripTranslation input output).r u v ↔ (stripTranslation x' y').r
      (upperMovingHomeomorph A hω u) (upperMovingHomeomorph A hω v) := by
  change (∃ a : ℝ, ∀ s t, u.val.map (stripParameter s, t) = v.val.map (stripParameter (s + a), t)) ↔
    (∃ a : ℝ, ∀ s t, (upperStrip A hω u.val).map (stripParameter s, t) =
      (upperStrip A hω v.val).map (stripParameter (s + a), t))
  exact exists_congr fun a ↦ forall_congr' fun s ↦ forall_congr' fun t ↦
    (upperStrip_eq_iff A hω u.val v.val (stripParameter s) (stripParameter (s + a)) t).symm

/-- The exact two native translation-quotient topologies are identified. -/
def upperModuliHomeomorph : StripModuli input output ≃ₜ StripModuli x' y' := by
  unfold StripModuli
  exact Homeomorph.Quotient.congr (upperMovingHomeomorph A hω)
    (upper_translation_iff A hω)

/-- The descended comparison sends a native representative to the
corresponding transformed square. -/
@[simp] theorem upperModuliHomeomorph_mk
    (u : {u : Strip P input output // u.Nonstationary}) :
    upperModuliHomeomorph A hω (Quotient.mk (stripTranslation input output) u) =
      Quotient.mk (stripTranslation x' y') (upperMovingHomeomorph A hω u) :=
  Quotient.congr_mk (upperMovingHomeomorph A hω).toEquiv
    (upper_translation_iff A hω) u

/-- Isolated points are preserved and reflected through the actual homeomorphism. -/
theorem upper_isolated_iff (q : StripModuli input output) :
    IsOpen ({upperModuliHomeomorph A hω q} : Set (StripModuli x' y')) ↔
      IsOpen ({q} : Set (StripModuli input output)) := by
  simpa only [Set.image_singleton] using
    ((upperModuliHomeomorph A hω).isOpen_image (s := {q}))

/-- Transport of the literal isolated fibres. -/
def upperIsolatedHomeomorph :
    SplitProduct.IsolatedStrip input output ≃ₜ SplitProduct.IsolatedStrip x' y' :=
  (upperModuliHomeomorph A hω).subtype (fun q ↦ (upper_isolated_iff A hω q).symm)

/-- Finiteness of either native isolated-strip carrier implies the other. -/
theorem upper_finite_isolated_iff :
    Finite (SplitProduct.IsolatedStrip input output) ↔ Finite (SplitProduct.IsolatedStrip x' y') :=
  (upperIsolatedHomeomorph A hω).toEquiv.finite_iff

end JainFirst.Floer.V4.UpperTransport

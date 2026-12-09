module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscMeasuredData
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives

/-! Legal traces of the literal measured value slot. The tube value is
identified with the original continuous completed-strip reader by
uniqueness on its own smooth represented core. No section, tube, or
pointwise representative of a measured jet is reselected. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ENNReal Manifold ZeroAtInfty

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer NativeInterface.V2 TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Sq" => ChordInterval × ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M}
  {centre : C(Sq,M)} {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X₀" => StripW1p δ Q.native.chart.planes 4
local notation "Xε" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- At each boundary point the very same measured readValue used by the
marked-neck sample belongs to the original native trace plane. This
holds for the completed measured source, not just its smooth core. -/
theorem readValue_mem_native_boundary_plane (v : Xε) (edge : Bool) (t : ℝ) :
    Q.readValue v (t, if edge then 1 else 0) ∈ Q.native.chart.planes edge t := by
  have hδ : 0 < δ := Q.native.realized.2.2.2.1
  obtain ⟨R,hR,hBoundary⟩ :=
    exists_growingStrip_vanishingRepresentative (E := E) δ hδ.le Q.native.chart.planes
  let S : Set X₀ := {u | Q.native.tube.value u = R u}
  have hS : IsClosed S := isClosed_eq Q.native.tube.value.continuous R.continuous
  have hOn : range (representedInclusion (E := E) δ Q.native.chart.planes) ⊆ S := by
    rintro _ ⟨a,rfl⟩
    rcases a with ⟨⟨ξ,u⟩,ha⟩
    change ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ Floer.closedStrip ∧
      (u.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ at ha
    rcases ha with ⟨hξ,hjet⟩
    change Q.native.tube.value u = R u
    ext w
    exact (Q.native.tube.value_smooth ξ u hξ hjet w).trans (hR ξ u hξ hjet w).symm
  have hOnClosed := closure_minimal hOn hS
  have heq (u : X₀) : Q.native.tube.value u = R u :=
    hOnClosed (denseRange_representedInclusion (E := E) δ Q.native.chart.planes u)
  let w : ClosedStripDomain :=
    ⟨(t, if edge then 1 else 0), by cases edge <;> simp [Floer.closedStrip]⟩
  have hw : closedStripValuePoint w.val = w :=
    Subtype.ext (closedStripValuePoint_coe w.property)
  change Q.readValue v w.val ∈ Q.native.chart.planes edge t
  rw [Q.readValue_eq,hw]
  change Q.native.tube.value (Q.sourceEquiv.symm v) w ∈ Q.native.chart.planes edge t
  rw [heq]
  exact hBoundary (Q.sourceEquiv.symm v) edge t

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.readValue_mem_native_boundary_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.readValue_mem_native_boundary_plane

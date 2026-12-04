module

public import JainFirst.Pairwise.CobordismFixedBoundaryCompactFreeVisits
public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingCommonRegular

/-! Compactness, when available for a carrier of the actual maps, permits
one fixed compact free region with a common open neighbourhood of all
protected time-target points. No strip compactness theorem is used here. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff

namespace JainFirst.Pairwise

open Floer GraphTrace EdgeCircleLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ProperSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I

/-- All maps in a supplied compact carrier of actual cross-incoming
zero-H strips meet one relatively compact admissible window. The
window's closed support room avoids the whole lower graph and both
complete chord graphs for each of the represented strips, and there is
one positive pair of frozen time collars. The compactness of the
carrier itself is a hypothesis. -/
theorem exists_cobordismFixedBoundary_crossIncoming_compactFreeWindow
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ → ℝ), Continuous σ →
      ∀ (P' : Set (Pair × N)) (rest : Set N)
      {form : SmoothTwoForm IM M} (A : StripData form),
      (∀ t x, A.hamiltonian (t, x) = 0) →
      ∀ {U : Set ℂ}, IsOpen U → {w : ℂ | w.im = σ w.re} ⊆ U →
      (let π := cobordismFixedBoundary_planarProjection (N := N) (I := I)
       ∀ (t : ℝ) (x : M), π x ∈ U → ∀ v : TangentSpace IM x,
         mvfderiv IM π x (A.complexStructure.tangentEndomorphism (t, x) v) =
           Complex.I * mvfderiv IM π x v) →
      ∀ (S : Set C(ChordInterval × ChordInterval, M)), IsCompact S →
      (∀ w ∈ S, ∃ (input output : HamiltonianChord A
          (cobordismFixedBoundaryLower σ P') (cobordismFixedBoundaryUpper hR rest))
          (u : Strip A input output), u.map = w ∧
          ((input.val chordStart).1.1.im = 0 ∧
            (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
           (output.val chordStart).1.1.im = 0 ∧
            (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)) →
      ∃ (s : Finset (ℝ × ℝ)) (K : Set (ℝ × M)) (ε : ℝ),
        IsCompact K ∧ K ⊆ cobordismFixedBoundary_crossIncomingFreeWindow C R σ ∧
        ε ∈ Ioo (0 : ℝ) (1 / 2) ∧ (∀ q ∈ K, q.1 ∈ Ioo ε (1 - ε)) ∧
        (∀ z ∈ s, z ∈ openStrip) ∧
        ∀ w ∈ S, ∃ z ∈ s, (z.2, stripMap w z) ∈ interior K := by
  obtain ⟨C,hC,hVisit⟩ := exists_cobordismFixedBoundary_crossIncomingFreeWindow
    (N := N) (I := I) hR hsmall
  refine ⟨C,hC,?_⟩
  intro σ hσ P' rest form A hZero U hU hGraph hJ S hS hActual
  let O := cobordismFixedBoundary_crossIncomingFreeWindow (N := N) C R σ
  have hO : IsOpen O := isOpen_cobordismFixedBoundary_crossIncomingFreeWindow C R hσ
  have hHit (w : C(ChordInterval × ChordInterval, M)) (hw : w ∈ S) :
      ∃ z ∈ openStrip, (z.2, stripMap w z) ∈ O := by
    obtain ⟨a,b,u,rfl,hEnds⟩ := hActual w hw
    exact (hVisit σ P' rest A u hZero hU hGraph hJ hEnds).2
  obtain ⟨s,K,hK,hKO,hs,hKVisits⟩ :=
    cobordismFixedBoundary_compactMapCarrier_finiteFreeVisits hS hO hHit
  obtain ⟨ε,hε,hTime⟩ :=
    cobordismFixedBoundary_support_inside_timeCollars hK (fun q hq ↦ (hKO hq).1)
  exact ⟨s,K,ε,hK,hKO,hε,hTime,hs,hKVisits⟩

end JainFirst.Pairwise

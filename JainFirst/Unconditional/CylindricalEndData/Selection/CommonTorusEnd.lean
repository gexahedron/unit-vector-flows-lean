module

public import JainFirst.Unconditional.CylindricalEndData.Selection.Main
public import JainFirst.Unconditional.CylindricalEndData.Main
public import JainFirst.Pairwise.NearbyTransverseHeight

/-!
# One incoming end member for the different incidence orders

Keep the same height, reference structures, upper ends and chord starts.
Only the lower parametrization changes. Intersect the escape neighbourhoods,
then set the cap before selecting any regular parameter. Each supplied
ordinary cap may come from a different order.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.Selection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise.GraphTrace JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

variable {V E ι ι' : Type} [Fintype V] [Fintype E] [DecidableEq E] [Finite ι] [Finite ι']
  (G : Graph V E) (φ : ι → ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Λ" => HilbertParameters
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)

/-- A common closed collar and a positive cap for all the original end
conditions. Every smaller positive weight works with one family and a
single parameter in any given open ball of the permitted Hilbert space. -/
theorem common_regular_end_member (a : D → Vec3)
    (hEnd : ∀ j (i : Finset E × Bool),
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G (φ j))
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (original : ι)
    (ordinary : ι' → ℝ) (hOrd : ∀ j, 0 < ordinary j) :
    ∃ U : Set Pt, EndCollar G edge hJ₀ Up hUp hR a U ∧
      ∃ β : ℝ, 0 < β ∧
      ∃ Q : EndFamily hJ₀ Up hUp a U,
        (∀ j, EndMembers G (φ j) edge hJ₀ Up hUp hR a U Q) ∧
        ∀ δ : ℝ, 0 < δ → δ < β →
          δ < 1 ∧ (∀ j, δ < ordinary j) ∧
          (∀ j, EndTupleWeight G (φ j) edge hR a U Q δ) ∧
          ∀ c : Λ, ∀ r : ℝ, 0 < r →
            ∃ p ∈ ball c r, ∀ j,
              EndTupleRegular G (φ j) edge hJ₀ Up hUp hR a U Q p δ := by
  have hFinite (i : Finset E × Bool) : Finite (EndChord G edge hR (P a i) i) := by
    unfold EndChord
    rw [← range_vertexBraneParam G (φ original)]
    exact finite_chords_of_nondegenerate_endpoints _
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate _ _
      (contMDiff_vertexBraneParam G (φ original)).continuous
      (contMDiff_nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i).continuous
      (hEnd original i)
  choose N hN hcap using fun j ↦ endTuple_at_height G (φ j) edge hR a (hEnd j) hFinite
  obtain ⟨U, hsub, hU⟩ :=
    smallCollars G edge hJ₀ Up hUp hR a hFinite (⋂ j, N j) (Filter.iInter_mem.mpr hN)
  choose b hb hreg using fun j ↦ hcap j U (hsub.trans (iInter_subset N j)) hU
  have he : ∀ᶠ δ : ℝ in 𝓝 0, δ < 1 ∧ (∀ j, δ < ordinary j) ∧ ∀ j, δ < b j :=
    (eventually_lt_nhds zero_lt_one).and
      ((Filter.eventually_all.mpr fun j ↦ eventually_lt_nhds (hOrd j)).and
        (Filter.eventually_all.mpr fun j ↦ eventually_lt_nhds (hb j)))
  obtain ⟨β, hβ, hall⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨Q⟩ := familyExists G edge hJ₀ Up hUp hR a U hU
  refine ⟨U, hU, β, hβ, Q,
    fun j ↦ membersOfFamily G (φ j) edge hJ₀ Up hUp hR a (hEnd j) hFinite U Q, ?_⟩
  intro δ hd hl
  obtain ⟨hd1, hdo, hdb⟩ := hall (show δ ∈ ball (0 : ℝ) β by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd] using hl)
  refine ⟨hd1, hdo, fun j ↦ (hreg j Q δ hd (hdb j)).1, ?_⟩
  intro c r hr
  have hrall : ∀ᶠ p in residual Λ, ∀ j,
      EndTupleRegular G (φ j) edge hJ₀ Up hUp hR a U Q p δ :=
    Filter.eventually_all.mpr fun j ↦ (hreg j Q δ hd (hdb j)).2
  obtain ⟨p, hp, hpball⟩ :=
    (dense_of_mem_residual hrall).exists_mem_open isOpen_ball (nonempty_ball.2 hr)
  exact ⟨p, hpball, hp⟩

end JainFirst.Unconditional.CylindricalEndData.Selection

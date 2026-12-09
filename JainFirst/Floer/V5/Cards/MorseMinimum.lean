module

public import JainFirst.Floer.V5.Geometry
public import JainFirst.TrineTopology
public import Mathlib.Analysis.Normed.Module.Connected
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
public import TauCeti.Geometry.Manifold.Morse.Persistence
import all JainFirst.Floer.V5.Geometry

/-!
# Morse functions with specified unique global minima

Openness of the Morse condition and a smooth cutoff which is one exactly at one point
give a unique global minimum on every nonempty compact parameter manifold. The
construction uses the actual brane atlases, including empty products. It discharges
`morse_minimum`; Morse--Smale incidence conditions are not asserted here.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

section CompactManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]

/-- A compact smooth manifold has a Morse function with a unique critical global minimum.
This assertion concerns global minima; it does not exclude other local minima. -/
theorem exists_isMorse_strict_global_minimum :
    ∃ (f : M → ℝ) (p : M), IsMorse I f ∧ p ∈ criticalPoints I f ∧
      ∀ q, q ≠ p → f p < f q := by
  obtain ⟨f, hf⟩ := exists_isMorse (I := I) (M := M)
  obtain ⟨p, -, hp⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty hf.contMDiff.continuous.continuousOn
  obtain ⟨ρ, hρ, hρrange, -, hρone⟩ :=
    (isClosed_singleton : IsClosed ({p} : Set M)).exists_contMDiff_tsupport_subset_eq_one_iff
      (I := I) isOpen_univ (subset_univ _)
  let f₀ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨f, hf.contMDiff⟩
  let r : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨ρ, hρ⟩
  have hcont : Continuous (fun t : ℝ ↦ f₀ - t • r) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ),
      IsMorse I ((f₀ - t • r : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) : M → ℝ) := by
    have hmem := (TauCeti.isOpen_setOf_isMorse (I := I) (M := M)).mem_nhds
      (show IsMorse I ((f₀ - (0 : ℝ) • r : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) : M → ℝ) by
        simpa only [zero_smul, sub_zero] using
          (show IsMorse I (f₀ : M → ℝ) from hf))
    exact hcont.continuousAt.eventually hmem
  obtain ⟨t, htmorse, ht⟩ := ((hevent.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)).exists
  refine ⟨fun q ↦ f q - t * ρ q, p, htmorse, ?_, ?_⟩
  · apply IsLocalMin.mem_criticalPoints
    exact (show IsMinOn (fun q ↦ f q - t * ρ q) univ p from fun q _ ↦ by
      have hpρ : ρ p = 1 := (hρone p).1 (mem_singleton p)
      have hpq : f p ≤ f q := hp (mem_univ q)
      have hqρ := (hρrange q).2
      change f p - t * ρ p ≤ f q - t * ρ q
      rw [hpρ]
      nlinarith).isLocalMin (univ_mem : univ ∈ 𝓝 p)
  · intro q hqp
    have hpρ : ρ p = 1 := (hρone p).1 (mem_singleton p)
    have hqρ : ρ q < 1 := lt_of_le_of_ne (hρrange q).2 fun h ↦
      hqp ((hρone q).2 h)
    have hpq : f p ≤ f q := hp (mem_univ q)
    change f p - t * ρ p < f q - t * ρ q
    rw [hpρ]
    nlinarith

end CompactManifold

variable {V E : Type} [Fintype V] [Fintype E]

/-- The actual brane parameter spaces are nonempty, including empty products. -/
instance (X : V2.Label) : Nonempty (braneSpace V E X) := by
  cases X <;> dsimp [braneSpace] <;> infer_instance

/-- Each actual parameter manifold is path connected. -/
instance (X : V2.Label) : PathConnectedSpace (braneSpace V E X) := by
  have : PathConnectedSpace UnitSphere :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (E := Vec3)
      (by rw [← Module.finrank_eq_rank]; norm_num [Vec3]) 0
      (zero_le_one : (0 : ℝ) ≤ 1))
  cases X <;> dsimp [braneSpace] <;> infer_instance

/-- All three actual supports admit the common Morse data required by the minimum card.
The critical and universal torus decorations use the same chosen function. -/
theorem exists_morseAdmissible : ∃ m : MorseData V E, MorseAdmissible m := by
  have h (X : V2.Label) :=
    exists_isMorse_strict_global_minimum (I := braneModel V E X) (M := braneSpace V E X)
  choose f p hf hp hmin using h
  exact ⟨⟨f, p⟩, fun X ↦ ⟨hf X, hp X, hmin X⟩⟩

/-- The specified minimum is a global minimum for the same function. -/
theorem MorseAdmissible.isMinOn {m : MorseData V E} (hm : MorseAdmissible m)
    (X : V2.Label) : IsMinOn (m.function X) univ (m.minimum X) := by
  intro p _
  by_cases hp : p = m.minimum X
  · exact hp ▸ le_rfl
  · exact ((hm X).2.2 p hp).le

/-- Every critical set of an admissible datum on the actual branes is finite. -/
theorem MorseAdmissible.finite_critical {m : MorseData V E} (hm : MorseAdmissible m)
    (X : V2.Label) : (Critical m X).Finite := by
  simpa using (hm X).1.finite_criticalPoints_inter isCompact_univ

/-- The actual cohomological Morse index of the chosen minimum is zero. -/
theorem MorseAdmissible.minimum_index {m : MorseData V E} (hm : MorseAdmissible m)
    (X : V2.Label) :
    manifoldMorseIndex (braneModel V E X) (m.function X) (m.minimum X) = 0 :=
  manifoldMorseIndex_eq_zero_of_isLocalMin ((hm X).1.contMDiff.of_le (by simp) _)
    ((hm.isMinOn X).isLocalMin (by simp))

/-- A Morse-graded geometry puts its literal minimum generator in even parity. -/
theorem minimumGenerator_degree {G : Graph V E} {g : TorusPlacement E}
    (D : HybridFloerGeometry G g) (hm : MorseAdmissible D.morse)
    (hdegree : MorseGrading D) (X : Option V2.Label) :
    D.degree X X (minimumGenerator G g D.morse hm X) = 0 := by
  rw [minimumGenerator, hdegree]
  simp only [hm.minimum_index, Nat.cast_zero]

end JainFirst.Floer.V5

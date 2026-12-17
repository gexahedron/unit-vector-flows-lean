module

public import JainFirst.Validation.HomotopyCompositionResidual.PhysicalAssembly

/-! A finite collection of eventual L⁴ bounds gives actual L⁴ representatives above one common threshold. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Validation.HomotopyCompositionResidual

local notation "ν" => (Measure.restrict (volume : Measure Point) openStrip)

theorem uniform_physical_bound {B V : Type} [Finite B] [NormedAddCommGroup V]
    (f : B → ℝ → Point → V) {δ : ℝ} (hδ : δ < 1)
    (rows : ∀ b : B, ∃ μ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      ∃ hf : MemLp (f b T) 4 ν, ‖hf.toLp (f b T)‖ ≤ C * Real.exp (-(min μ (1 - δ) * T))) :
    ∃ κ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ T₀ ≥ (0 : ℝ),
      ∀ (b : B) (T : ℝ), T₀ ≤ T → ∃ hf : MemLp (f b T) 4 ν,
        ‖hf.toLp (f b T)‖ ≤ C * Real.exp (-(κ * T)) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  choose μ hμ L hL h using rows
  obtain ⟨κ,hκ,C,hC,t,ht,hb⟩ :=
    finite_original_composition_physical_L4 f μ hδ hμ (fun b ↦ by
      refine ⟨L b,hL b,?_⟩
      filter_upwards [h b] with T hx
      exact fun _ ↦ hx.choose_spec)
  have he : ∀ᶠ T : ℝ in atTop, ∀ b, MemLp (f b T) 4 ν := by
    refine eventually_all.mpr fun b ↦ ?_
    filter_upwards [h b] with T hx
    exact hx.choose
  obtain ⟨s,hs⟩ := eventually_atTop.mp he
  refine ⟨κ,hκ,C,hC,max t s,ht.trans (le_max_left _ _),?_⟩
  intro b T hT
  exact ⟨hs T ((le_max_right t s).trans hT) b,hb b T ((le_max_left t s).trans hT) _⟩

end JainFirst.Unconditional.FixedContinuationFiniteness

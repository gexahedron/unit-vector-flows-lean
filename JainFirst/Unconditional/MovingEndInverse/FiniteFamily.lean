module

public import JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier
import all JainFirst.Floer.ContinuationCore

/-! Finiteness of a varying-length fibre from convergence in the original product and local uniqueness. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingEndInverse

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

open JainFirst.Unconditional.RelativeHomotopyChartCover

variable {E H M P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace P] {form : SmoothTwoForm I M}
  (D : ℝ × P → ContinuationData form)
  (lower upper : ℝ × P → ChordInterval → Set M)
  (input output : C(ChordInterval, M)) (c : P)

local notation "Sol" t:max => ContinuationStrip (D (t,c)) (lower (t,c)) (upper (t,c)) input output
local notation "point" => nativePoint D lower upper input output

theorem finite_from_limits (A : ∀ t : ℝ, Sol t → Prop)
    (h : ∀ (T : ℕ → ℝ) (u : ∀ n, Sol (T n)), (∀ n, A (T n) (u n)) →
      ∃ (σ : ℕ → ℕ) (t : ℝ) (v : Sol t), StrictMono σ ∧
        Tendsto (T ∘ σ) atTop (𝓝 t) ∧ Tendsto (fun n ↦ (u (σ n)).map) atTop (𝓝 v.map) ∧
        ∀ᶠ z in 𝓝 (point (t,c) v), z.val.1.2 = c → z = point (t,c) v) :
    Finite (Σ t, {u : Sol t // A t u}) := by
  let X := Σ t, {u : Sol t // A t u}
  let x (p : X) := point (p.1,c) p.2.val
  have hx : Injective x := by
    rintro ⟨t,⟨u,hu⟩⟩ ⟨r,⟨v,hv⟩⟩ he
    have ht : t = r := congrArg (fun z ↦ z.val.1.1) he
    subst r
    have hm : u.map = v.map := congrArg (fun z ↦ z.val.2) he
    have hu' : u = v := by cases u; cases v; congr
    subst v
    rfl
  by_contra hf
  let _ : Infinite X := ⟨hf⟩
  let f : ℕ ↪ X := Infinite.natEmbedding _
  obtain ⟨σ,t,v,hσ,ht,hm,hi⟩ :=
    h (fun n ↦ (f n).1) (fun n ↦ (f n).2.val) (fun n ↦ (f n).2.property)
  have hc : Tendsto (fun _ : ℕ ↦ c) atTop (𝓝 c) := tendsto_const_nhds
  have he : Tendsto (fun n ↦ x (f (σ n))) atTop (𝓝 (point (t,c) v)) := by
    rw [tendsto_subtype_rng]
    exact (ht.prodMk_nhds hc).prodMk_nhds hm
  have eq : ∀ᶠ n in atTop, x (f (σ n)) = point (t,c) v := by
    filter_upwards [he.eventually hi] with n hn
    exact hn rfl
  obtain ⟨i,hi⟩ := eq.exists
  obtain ⟨j,hj,hij⟩ := (eq.and (eventually_gt_atTop i)).exists
  exact hij.ne (hσ.injective (f.injective (hx (hi.trans hj.symm))))

end JainFirst.Unconditional.MovingEndInverse

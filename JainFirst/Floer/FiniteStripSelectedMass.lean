module

public import JainFirst.Floer.StripSelectedBodyEnergy
import all JainFirst.Floer.StripSelectedBodyEnergy
import all JainFirst.StripCompactnessEnergy
import all JainFirst.Floer.StripCore

/-!
# The exact finite-body partition of native strip energy

Vertical cuts give a telescoping partition into closed thick bodies and
intervening gaps, with the original two half-strip tails. The measure-zero
shared boundaries do not duplicate any energy, so the exact formula is
valid also when some closed gaps have zero length.
-/

@[expose] public noncomputable section

open Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "T" => Icc (0 : ℝ) 1

private theorem finite_left_right_telescope {N : ℕ} (a b : Fin (N + 1) → ℝ) :
    (∑ i, (b i - a i)) + (∑ i : Fin N, (a i.succ - b i.castSucc)) = b (Fin.last N) - a 0 := by
  simp only [Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ a, Fin.sum_univ_castSucc b]
  ring

/-- Split the closed-strip integral at all finite cuts in the original
longitudinal variable. No assumption is made about where the mass lies. -/
theorem integral_strip_eq_finite_body_gap_sum {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f ((univ : Set ℝ) ×ˢ T)) {N : ℕ}
    (a b : Fin (N + 1) → ℝ) (hBody : ∀ i, a i ≤ b i)
    (hNeck : ∀ i : Fin N, b i.castSucc ≤ a i.succ) :
    (∫ z in (univ : Set ℝ) ×ˢ T, f z) =
      (∫ z in Iic (a 0) ×ˢ T, f z) + (∑ i, ∫ z in Icc (a i) (b i) ×ˢ T, f z) +
      (∑ i : Fin N, ∫ z in Icc (b i.castSucc) (a i.succ) ×ˢ T, f z) +
      (∫ z in Ici (b (Fin.last N)) ×ˢ T, f z) := by
  let F (t : ℝ) := ∫ z in Iic t ×ˢ T, f z
  have hdiff (s t : ℝ) (h : s ≤ t) : (∫ z in Icc s t ×ˢ T, f z) = F t - F s := by
    change _ = (∫ z in Iic t ×ˢ T, f z) - (∫ z in Iic s ×ˢ T, f z)
    rw [integral_left_strip_cut hf h]
    ring
  rw [integral_split_strip_at hf (b (Fin.last N))]
  simp_rw [fun i ↦ hdiff _ _ (hBody i), fun i : Fin N ↦ hdiff _ _ (hNeck i)]
  have he := finite_left_right_telescope (F ∘ a) (F ∘ b)
  simp only [Function.comp_apply] at he
  change F (b (Fin.last N)) + _ = F (a 0) + _ + _ + _
  linarith only [he]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- The non-overlapping finite cut formula for the actual native energy. -/
theorem Strip.energy_eq_finite_body_gap_sum (u : Strip P input output) {N : ℕ}
    (a b : Fin (N + 1) → ℝ) (hBody : ∀ i, a i ≤ b i)
    (hNeck : ∀ i : Fin N, b i.castSucc ≤ a i.succ) :
    u.energy =
      (∫ z in Iic (a 0) ×ˢ T, stripDensity P u.map z) +
      (∑ i, ∫ z in Icc (a i) (b i) ×ˢ T, stripDensity P u.map z) +
      (∑ i : Fin N, ∫ z in Icc (b i.castSucc) (a i.succ) ×ˢ T, stripDensity P u.map z) +
      (∫ z in Ici (b (Fin.last N)) ×ˢ T, stripDensity P u.map z) := by
  have hi : IntegrableOn (stripDensity P u.map) ((univ : Set ℝ) ×ˢ T) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact u.finiteEnergy
  rw [Strip.energy, restrict_openStrip_eq_closedStrip]
  exact integral_strip_eq_finite_body_gap_sum hi a b hBody hNeck

/-- The two original half-strip tails differ by the exact finite gap mass. -/
theorem Strip.right_tail_mass_eq_gap_add (u : Strip P input output) {a b : ℝ} (hab : a ≤ b) :
    (∫ z in Ici a ×ˢ T, stripDensity P u.map z) =
      (∫ z in Icc a b ×ˢ T, stripDensity P u.map z) +
      ∫ z in Ici b ×ˢ T, stripDensity P u.map z := by
  have hi : IntegrableOn (stripDensity P u.map) ((univ : Set ℝ) ×ˢ T) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact u.finiteEnergy
  have h₀ := integral_split_strip_at hi a
  have h₁ := integral_split_strip_at hi b
  have hmid := integral_left_strip_cut hi hab
  linarith only [h₀, h₁, hmid]

/-- The left-tail version of the same original-density identity. -/
theorem Strip.left_tail_mass_eq_add_gap (u : Strip P input output) {a b : ℝ} (hab : a ≤ b) :
    (∫ z in Iic b ×ˢ T, stripDensity P u.map z) =
      (∫ z in Iic a ×ˢ T, stripDensity P u.map z) +
      ∫ z in Icc a b ×ˢ T, stripDensity P u.map z := by
  have hi : IntegrableOn (stripDensity P u.map) ((univ : Set ℝ) ×ˢ T) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact u.finiteEnergy
  exact integral_left_strip_cut hi hab

end JainFirst.Floer

module

public import JainFirst.Pairwise.HamiltonianImageContinuationClassArea
public import JainFirst.Pairwise.StripFullWindowArea
public import JainFirst.Floer.IsolatedStripCore
public import JainFirst.Floer.StripOrbitEnergy
public import Mathlib.Data.Matrix.Basic
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
import all JainFirst.StripCompactnessMonotonePeriods
import all JainFirst.StripEnergyClass
import Mathlib.Tactic.Linarith

/-!
# No directed cycle in the error of the based torus comparison

Column inputs lie at positive infinity. The endpoint correction is
retained on every strip, including both orders of the two factors in a
matrix entry. The state index holds the neck fixed on each relative
level. Different levels need not have the same finite neck.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Interval Manifold Topology

namespace JainFirst.Floer.TorusHomotopy

open SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {X K : Type} [Fintype X] [Field K]

/-- Every level records its actual area and its state index. The intermediate
object is the same full chord on both sides of each join. -/
inductive Matched (level : X → X → ℝ → ℤ → Prop) : X → X → ℝ → ℤ → Prop
  | one {x y a i} : level x y a i → Matched level x y a i
  | join {x y z a b i j} : Matched level x y a i → Matched level y z b j →
      Matched level x z (a + b) (i + j)

private theorem summand {d h : Matrix X X K} {x y : X} (hxy : (d * h) y x ≠ 0) :
    ∃ z, h z x ≠ 0 ∧ d y z ≠ 0 := by
  by_contra hn
  apply hxy
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases e : h z x = 0
  · rw [e, mul_zero]
  · have ed : d y z = 0 := by
      by_contra hne
      exact hn ⟨z, e, hne⟩
    rw [ed, zero_mul]

/-- A nonzero summand in either order gives a two-level string of
index zero and strictly positive area after endpoint correction. A
nonempty path preserves both properties. -/
theorem error_acyclic (d h : Matrix X X K) (endTerm : X → ℝ)
    (level : X → X → ℝ → ℤ → Prop)
    (hd : ∀ x y, d y x ≠ 0 →
      ∃ a, level x y a 1 ∧ Real.pi ≤ a + (endTerm x - endTerm y))
    (hh : ∀ x y, h y x ≠ 0 →
      ∃ a, level x y a (-1) ∧ -Real.pi < a + (endTerm x - endTerm y))
    (closed : ∀ x a, Matched level x x a 0 → a = 0) :
    ∀ x, ¬ Relation.TransGen (fun u v ↦ (d * h + h * d) v u ≠ 0) x x := by
  let P (x y : X) := ∃ a, Matched level x y a 0 ∧ 0 < a + (endTerm x - endTerm y)
  have step (x y : X) (hxy : (d * h + h * d) y x ≠ 0) : P x y := by
    rw [Matrix.add_apply] at hxy
    by_cases hn : (d * h) y x = 0
    · rw [hn, zero_add] at hxy
      obtain ⟨z, hx, hy⟩ := summand hxy
      obtain ⟨a, ha, h₁⟩ := hd _ _ hx
      obtain ⟨b, hb, h₂⟩ := hh _ _ hy
      exact ⟨a + b, by simpa using (Matched.one ha).join (.one hb), by linarith⟩
    · obtain ⟨z, hx, hy⟩ := summand hn
      obtain ⟨a, ha, h₁⟩ := hh _ _ hx
      obtain ⟨b, hb, h₂⟩ := hd _ _ hy
      exact ⟨a + b, by simpa using (Matched.one ha).join (.one hb), by linarith⟩
  have path (x y : X) (p : Relation.TransGen (fun u v ↦ (d * h + h * d) v u ≠ 0) x y) :
      P x y := by
    induction p with
    | single e => exact step _ _ e
    | tail _ e ih =>
      obtain ⟨a, ha, h₁⟩ := ih
      obtain ⟨b, hb, h₂⟩ := step _ _ e
      exact ⟨a + b, by simpa using ha.join hb, by linarith⟩
  intro x p
  obtain ⟨a, ha, hpos⟩ := path x x p
  rw [closed x a ha, sub_self, add_zero] at hpos
  exact lt_irrefl _ hpos

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

local notation "Neck" => Ici (0 : ℝ)
local notation "Ch" => HamiltonianChord A L₀ L₁

/-- Symplectic area on the exhausting full-width windows, in the coordinates
used for the native class comparison. -/
def area (Ω : SmoothTwoForm I M) (u : C(ChordInterval × ChordInterval, M)) : ℝ :=
  limUnder atTop (fun n : ℕ ↦ ∫ z in Icc (-(n : ℝ)) n ×ˢ Icc (0 : ℝ) 1,
    stripSymplecticAreaDensity Ω (stripMap u) z)

/-- The relative coefficient family has already been selected. Only its
neck varies. Both physical branes and both entire paths are fixed. -/
abbrev Relative (D : Neck → ContinuationData form) (T : Neck) (x y : Ch) :=
  ContinuationStrip (D T) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val y.val

/-- Only genuinely isolated autonomous orbits and the chosen state-index
minus one locus are used. The predicate on the latter retains all its data. -/
def Level (D : Neck → ContinuationData form)
    (counted : ∀ T, ∀ x y : Ch, Relative D T x y → Prop)
    (x y : Ch) (a : ℝ) (i : ℤ) : Prop :=
  (∃ u : {u : Strip A x y // u.Nonstationary},
    IsOpen ({Quotient.mk (stripTranslation x y) u} : Set (StripModuli x y)) ∧
    a = area form u.val.map ∧ i = 1) ∨
  (∃ (T : Neck) (u : Relative D T x y),
    0 < T.val ∧ counted T x y u ∧ a = area form u.map ∧ i = -1)

variable [FiniteDimensional ℝ E]

private theorem rigid_area (hω : form.IsNondegenerate) (x y : Ch) (u : Strip A x y) :
    area form u.map = u.energy - (x.hamiltonianIntegral - y.hamiltonianIntegral) := by
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hb
  exact (u.tendsto_integral_symplecticArea_full_windows hω ha hb).limUnder_eq

omit [FiniteDimensional ℝ E] in
private theorem end_eq (x : Ch) :
    continuationEndIntegral (fun t m ↦ A.hamiltonian (t, m)) x.val =
      x.hamiltonianIntegral := by
  rw [continuationEndIntegral, HamiltonianChord.hamiltonianIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

variable [CompactSpace M]

private theorem relative_bound (hω : form.IsNondegenerate)
    (D : Neck → ContinuationData form) (T : Neck)
    (he : (D T).ExactOnStripData A (Iic (-T.val)) ∧
          (D T).ExactOnStripData A (Ici (T.val + 1)))
    (hi : IntegrableOn (fun z ↦ ⨆ m, |(D T).curvature z m|) openStrip)
    (hs : (⨆ t, ∫ z in openStrip, ⨆ m, |(D t).curvature z m|) < Real.pi)
    (hbd : BddAbove (range (fun t ↦ ∫ z in openStrip, ⨆ m, |(D t).curvature z m|)))
    (x y : Ch) (u : Relative D T x y) :
    -Real.pi < area form u.map + (x.hamiltonianIntegral - y.hamiltonianIntegral) := by
  let H₀ (t : ℝ) (m : M) := A.hamiltonian (t, m)
  have hH : Continuous (uncurry H₀) := A.hamiltonian.contMDiff.continuous
  have hend : (D T).CylindricalEnds (T.val + 1) H₀ H₀ := by
    refine ⟨fun s h ↦ he.1.hamiltonian s ?_, fun s h ↦ he.2.hamiltonian s h.le⟩
    exact show s ≤ -T.val by linarith
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hb
  have hw := (u.tendsto_integral_symplecticArea_full_windows_with_curvature
    hω hend hH hH ha hb).limUnder_eq
  rw [area, hw, end_eq x, end_eq y]
  let f (z : ℝ × ℝ) := (D T).curvature z (stripMap u.map z)
  have hc : IntegrableOn f openStrip := u.curvature_integrable hend
  have hle : |∫ z in openStrip, f z| ≤ ∫ z in openStrip, ⨆ m, |(D T).curvature z m| := by
    refine abs_integral_le_integral_abs.trans (integral_mono hc.abs hi ?_)
    intro z
    have hc' : Continuous (fun m ↦ |(D T).curvature z m|) :=
      ((D T).continuous_curvature.comp ((continuous_const (y := z)).prodMk continuous_id)).abs
    exact le_ciSup (isCompact_range hc').bddAbove (stripMap u.map z)
  have hlt : |∫ z in openStrip, f z| < Real.pi :=
    hle.trans_lt ((le_ciSup hbd T).trans_lt hs)
  change -Real.pi < u.energy - _ + (∫ z in openStrip, f z) + _
  linarith [(abs_lt.mp hlt).1, u.energy_nonneg]

/-- The nonzero entries of the actual finite matrices supply, respectively,
an isolated orbit of energy π and a counted relative strip. The only
closed comparison used here is the signed index and area of the stationary
source minus the matched string. No energy equality for a string is assumed. -/
theorem compact_error_acyclic (hω : form.IsNondegenerate)
    [Fintype Ch] (d h : Matrix Ch Ch K)
    (D : Neck → ContinuationData form)
    (counted : ∀ T, ∀ x y : Ch, Relative D T x y → Prop)
    (he : ∀ T, (D T).ExactOnStripData A (Iic (-T.val)) ∧
          (D T).ExactOnStripData A (Ici (T.val + 1)))
    (hi : ∀ T, IntegrableOn (fun z ↦ ⨆ m, |(D T).curvature z m|) openStrip)
    (hbd : BddAbove (range (fun t ↦ ∫ z in openStrip, ⨆ m, |(D t).curvature z m|)))
    (hs : (⨆ t, ∫ z in openStrip, ⨆ m, |(D t).curvature z m|) < Real.pi)
    (hd : ∀ x y : Ch, d y x ≠ 0 → ∃ q : IsolatedStrip x y, q.val.energy = Real.pi)
    (hh : ∀ x y : Ch, h y x ≠ 0 →
      ∃ (T : Neck) (u : Relative D T x y), 0 < T.val ∧ counted T x y u)
    (compare : ∀ x a i, Matched (Level D counted) x x a i →
      ∃ μ : ℤ, 0 - i = μ ∧ 0 - a = Real.pi * (μ : ℝ)) :
    ∀ x, ¬ Relation.TransGen (fun u v ↦ (d * h + h * d) v u ≠ 0) x x := by
  apply error_acyclic d h (fun x ↦ x.hamiltonianIntegral) (Level D counted)
  · intro x y hxy
    obtain ⟨⟨q, hq⟩, hπ⟩ := hd x y hxy
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    change u.val.energy = Real.pi at hπ
    refine ⟨area form u.val.map, Or.inl ⟨u, hq, rfl, rfl⟩, ?_⟩
    rw [rigid_area hω x y u.val, hπ, sub_add_cancel]
  · intro x y hxy
    obtain ⟨T, u, hT, hu⟩ := hh x y hxy
    exact ⟨area form u.map, Or.inr ⟨T, u, hT, hu, rfl, rfl⟩,
      relative_bound hω D T (he T) (hi T) hs hbd x y u⟩
  · intro x a ha
    obtain ⟨μ, hμ, harea⟩ := compare x a 0 ha
    rw [← hμ] at harea
    simpa using harea

end JainFirst.Floer.TorusHomotopy

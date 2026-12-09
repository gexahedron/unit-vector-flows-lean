module

public import JainFirst.StripCompactnessHamiltonianEnergy
import all JainFirst.StripCompactnessEnergy
import all JainFirst.Floer.Strip
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bounded-energy cuts of an actual Hamiltonian strip

An integrable function cannot remain bounded below by a positive constant on
either infinite half-line. The cuts can be chosen in any prescribed set of
full measure. Applying this observation to the actual Floer density gives
exhausting cuts with integrable slices and any fixed positive energy bound.
The argument uses no derivative decay or regularity of the slice-energy
function.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

/-- An integrable real function has arbitrarily late values below any
positive bound, even after imposing an almost-everywhere condition. -/
theorem exists_ge_le_of_integrable_ae {q : ℝ → ℝ} (hq : Integrable q)
    {P : ℝ → Prop} (hP : ∀ᵐ s, P s) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, a ≤ s ∧ P s ∧ q s ≤ ε := by
  by_contra h
  have hInt : IntegrableOn (fun _ : ℝ ↦ ε) (Ici a) := by
    refine hq.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici, ae_restrict_of_ae hP]
      with s hs hPs
    rw [Real.norm_of_nonneg hε.le]
    exact (lt_of_not_ge (fun hle ↦ h ⟨s, hs, hPs, hle⟩)).le
  have hbad := (integrableOn_const_iff (C := ε)).1 hInt
  simp [Real.volume_Ici, hε.ne'] at hbad

/-- The analogous bounded values exist arbitrarily far towards the negative end. -/
theorem exists_le_le_of_integrable_ae {q : ℝ → ℝ} (hq : Integrable q)
    {P : ℝ → Prop} (hP : ∀ᵐ s, P s) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, s ≤ a ∧ P s ∧ q s ≤ ε := by
  by_contra h
  have hInt : IntegrableOn (fun _ : ℝ ↦ ε) (Iic a) := by
    refine hq.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Iic, ae_restrict_of_ae hP]
      with s hs hPs
    rw [Real.norm_of_nonneg hε.le]
    exact (lt_of_not_ge (fun hle ↦ h ⟨s, hs, hPs, hle⟩)).le
  have hbad := (integrableOn_const_iff (C := ε)).1 hInt
  simp [Real.volume_Iic, hε.ne'] at hbad

/-- Simultaneous exhausting sequences with a fixed positive bound can retain
any almost-everywhere property of the original integrable function. -/
theorem exists_exhausting_cuts_of_integrable_ae {q : ℝ → ℝ} (hq : Integrable q)
    {P : ℝ → Prop} (hP : ∀ᵐ s, P s) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      ∀ n, a n ≤ -(n : ℝ) ∧ (n : ℝ) ≤ b n ∧
        P (a n) ∧ P (b n) ∧ q (a n) ≤ ε ∧ q (b n) ≤ ε := by
  choose a ha using fun n : ℕ ↦ exists_le_le_of_integrable_ae hq hP (-(n : ℝ)) hε
  choose b hb using fun n : ℕ ↦ exists_ge_le_of_integrable_ae hq hP (n : ℝ) hε
  exact ⟨a, b,
    tendsto_atBot_mono (fun n ↦ (ha n).1)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop),
    tendsto_atTop_mono (fun n ↦ (hb n).1) tendsto_natCast_atTop_atTop,
    fun n ↦ ⟨(ha n).1, (hb n).1, (ha n).2.1, (hb n).2.1,
      (ha n).2.2, (hb n).2.2⟩⟩

namespace Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The integral of the actual Floer density over one closed vertical slice. -/
def Strip.sliceEnergy (u : Strip D input output) (s : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, stripDensity D u.map (s, t)

/-- Slice energy is nonnegative, regardless of integrability at the chosen slice. -/
theorem Strip.sliceEnergy_nonneg (u : Strip D input output) (s : ℝ) :
    0 ≤ u.sliceEnergy s := by
  rw [Strip.sliceEnergy, integral_Icc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo (fun t ht ↦ u.density_nonneg ht)

/-- Finite strip energy implies integrability of the actual slice-energy function. -/
theorem Strip.integrable_sliceEnergy (u : Strip D input output) :
    Integrable u.sliceEnergy := by
  have hi : IntegrableOn (stripDensity D u.map)
      ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact u.finiteEnergy
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ] at hi
  exact hi.integral_prod_left

/-- Almost every vertical slice has an integrable actual Floer density. -/
theorem Strip.ae_integrable_density_slice (u : Strip D input output) :
    ∀ᵐ s, IntegrableOn (fun t ↦ stripDensity D u.map (s, t)) (Icc (0 : ℝ) 1) := by
  have hi : IntegrableOn (stripDensity D u.map)
      ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
    exact u.finiteEnergy
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ] at hi
  exact hi.prod_right_ae

/-- Actual Hamiltonian strips admit exhausting cuts whose slices are integrable
and whose slice energies satisfy any prescribed positive bound. -/
theorem Strip.exists_energy_controlled_cuts (u : Strip D input output)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℕ → ℝ, Tendsto a atTop atBot ∧ Tendsto b atTop atTop ∧
      ∀ n, a n ≤ -(n : ℝ) ∧ (n : ℝ) ≤ b n ∧
        IntegrableOn (fun t ↦ stripDensity D u.map (a n, t)) (Icc (0 : ℝ) 1) ∧
        IntegrableOn (fun t ↦ stripDensity D u.map (b n, t)) (Icc (0 : ℝ) 1) ∧
        u.sliceEnergy (a n) ≤ ε ∧ u.sliceEnergy (b n) ≤ ε :=
  exists_exhausting_cuts_of_integrable_ae u.integrable_sliceEnergy
    u.ae_integrable_density_slice hε

end Floer

end JainFirst

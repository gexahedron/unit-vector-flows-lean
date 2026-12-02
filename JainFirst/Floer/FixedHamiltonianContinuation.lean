module

public import JainFirst.Floer.ContinuationEnds
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnds

/-!
# Continuation with a fixed Hamiltonian

The almost-complex structure may depend on both strip coordinates. When the
Hamiltonian is independent of the longitudinal coordinate, its actual curvature
vanishes. The native continuation energy identity therefore has only the
Hamiltonian endpoint correction. In particular, changing the almost-complex
structure contributes no curvature term to an energy comparison.

These statements concern actual native continuation solutions. The final
energy comparison takes geometric area limits as inputs; it does not identify
those limits with labelled classes or assume an index--area formula.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {K : ℝ → M → ℝ}

/-- Independence of the longitudinal coordinate makes the native curvature
zero, regardless of the domain dependence of the almost-complex structure. -/
theorem ContinuationData.curvature_eq_zero_of_fixed_hamiltonian
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x)
    (z : ℝ × ℝ) (x : M) : D.curvature z x = 0 := by
  rw [ContinuationData.curvature,
    show (fun w : ℝ × ℝ ↦ D.hamiltonian (w, x)) =
      (fun w ↦ K w.2 x) from funext (fun w ↦ hH w x)]
  exact fderiv_comp_snd_apply_mk_zero (fun t ↦ K t x) z 1

/-- Smooth native data supply continuity of their fixed Hamiltonian. -/
theorem ContinuationData.continuous_fixed_hamiltonian
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x) :
    Continuous (uncurry K) := by
  have h : Continuous (fun p : ℝ × M ↦ D.hamiltonian ((0, p.1), p.2)) :=
    D.hamiltonian.contMDiff.continuous.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  exact h.congr (fun p ↦ hH (0, p.1) p.2)

/-- A fixed Hamiltonian has the same Hamiltonian on both cylindrical ends. -/
theorem ContinuationData.cylindricalEnds_of_fixed_hamiltonian
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x) (R : ℝ) :
    D.CylindricalEnds R K K :=
  ⟨fun s _ t x ↦ hH (s, t) x, fun s _ t x ↦ hH (s, t) x⟩

/-- The curvature correction vanishes for every map, with no confinement
or integrability hypothesis needed for this zero function. -/
theorem ContinuationData.integral_curvature_eq_zero_of_fixed_hamiltonian
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x) (v : ℝ × ℝ → M) :
    (∫ z in openStrip, D.curvature z (v z)) = 0 := by
  simp only [D.curvature_eq_zero_of_fixed_hamiltonian hH, integral_zero]

variable [FiniteDimensional ℝ E]
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The area limit for an actual fixed-Hamiltonian continuation solution has
the same endpoint correction as an ordinary strip. -/
theorem ContinuationStrip.tendsto_area_rectangles_fixed_hamiltonian
    (hω : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x)
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hab : ∀ n, a n ≤ b n) (hcpos : ∀ n, 0 < c n)
    (hcd : ∀ n, c n ≤ d n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      continuationAreaDensity (form := form) u.map z) atTop
      (𝓝 (u.energy - continuationEndIntegral K input + continuationEndIntegral K output)) := by
  have h := u.tendsto_area_rectangles hω
    (D.cylindricalEnds_of_fixed_hamiltonian hH 0)
    (D.continuous_fixed_hamiltonian hH) (D.continuous_fixed_hamiltonian hH)
    ha hb hc hd hab hcpos hcd hdlt
  simpa only [D.integral_curvature_eq_zero_of_fixed_hamiltonian hH, add_zero] using h

/-- A geometric area limit gives the exact native energy when only the
almost-complex structure varies. No unspecified continuation allowance remains. -/
theorem ContinuationStrip.energy_eq_of_area_limit_fixed_hamiltonian
    (hω : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x)
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hab : ∀ n, a n ≤ b n) (hcpos : ∀ n, 0 < c n)
    (hcd : ∀ n, c n ≤ d n) (hdlt : ∀ n, d n < 1)
    {A : ℝ} (hA : Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      continuationAreaDensity (form := form) u.map z) atTop (𝓝 A)) :
    u.energy = A + continuationEndIntegral K input - continuationEndIntegral K output := by
  have h := tendsto_nhds_unique hA
    (u.tendsto_area_rectangles_fixed_hamiltonian hω hH ha hb hc hd hab hcpos hcd hdlt)
  linarith

/-- Conversion to the convention `ι_X ω = -dK`: the native Hamiltonian is
`-K`, and the native output is the negative (source) end. This gives exactly
area plus the source action minus the target action. -/
theorem ContinuationStrip.energy_eq_of_area_limit_negativeHamiltonianConvention
    (hω : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = -K z.2 x)
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hab : ∀ n, a n ≤ b n) (hcpos : ∀ n, 0 < c n)
    (hcd : ∀ n, c n ≤ d n) (hdlt : ∀ n, d n < 1)
    {A : ℝ} (hA : Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      continuationAreaDensity (form := form) u.map z) atTop (𝓝 A)) :
    u.energy = A + continuationEndIntegral K output - continuationEndIntegral K input := by
  have h := u.energy_eq_of_area_limit_fixed_hamiltonian (K := fun t p ↦ -K t p) hω hH
    ha hb hc hd hab hcpos hcd hdlt hA
  simp only [continuationEndIntegral, intervalIntegral.integral_neg] at h ⊢
  linarith

/-- For two actual solutions with the same Hamiltonian and endpoints, all
Hamiltonian terms cancel even when their almost-complex structures differ. -/
theorem continuation_energy_sub_eq_area_sub
    {D' : ContinuationData form}
    {lower' upper' : ChordInterval → Set M}
    (hω : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output)
    (v : ContinuationStrip D' lower' upper' input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x)
    (hH' : ∀ z x, D'.hamiltonian (z, x) = K z.2 x)
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hab : ∀ n, a n ≤ b n) (hcpos : ∀ n, 0 < c n)
    (hcd : ∀ n, c n ≤ d n) (hdlt : ∀ n, d n < 1)
    {A B : ℝ}
    (hA : Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      continuationAreaDensity (form := form) u.map z) atTop (𝓝 A))
    (hB : Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      continuationAreaDensity (form := form) v.map z) atTop (𝓝 B)) :
    u.energy - v.energy = A - B := by
  rw [u.energy_eq_of_area_limit_fixed_hamiltonian hω hH ha hb hc hd hab hcpos hcd hdlt hA,
    v.energy_eq_of_area_limit_fixed_hamiltonian hω hH' ha hb hc hd hab hcpos hcd hdlt hB]
  ring

end JainFirst.Floer

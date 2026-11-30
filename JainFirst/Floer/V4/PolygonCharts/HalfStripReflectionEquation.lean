module

public import JainFirst.Floer.V4.PolygonCharts.HalfStripReflection
public import JainFirst.Floer.V4.PolygonCharts.HalfStripClosedEquation

/-! Cauchy–Riemann equations on the original and reflected half-strips. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "R" => halfStripReflection

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem reflected_cr (J : SmoothAlmostComplexStructure I M) (x : M)
    {A B : (ℝ × ℝ) →L[ℝ] TangentSpace I x} (hD : A = -B)
    (h : B (0, 1) = J x (B (1, 0))) : A (0, 1) = J x (A (1, 0)) := by
  rw [hD]
  change -(B (0, 1)) = J x (-(B (1, 0)))
  exact (congrArg Neg.neg h).trans (map_neg (J.toEndomorphism x) _).symm

omit [IsManifold I ∞ M] in
/-- At interior times the within-strip derivative is the full derivative,
and the reflected derivative is its negative. -/
theorem mfderiv_comp_halfStripReflection (u : ℝ × ℝ → M) {s t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (mfderiv P I (u ∘ R) (s, t) : (ℝ × ℝ) →L[ℝ] E) =
      -mfderiv P I u (R (s, t)) := by
  have hS : S ∈ 𝓝 (s, t) := prod_mem_nhds univ_mem (Icc_mem_nhds ht.1 ht.2)
  have ht' := halfStripReflection_time_mem_interior ht
  have hSR : S ∈ 𝓝 (R (s, t)) := by
    rw [halfStripReflection_apply]
    exact prod_mem_nhds univ_mem (Icc_mem_nhds ht'.1 ht'.2)
  simpa only [mfderivWithin_of_mem_nhds hS, mfderivWithin_of_mem_nhds hSR] using
    mfderivWithin_comp_halfStripReflection (I := I) u (z := (s, t))
      ⟨mem_univ _, Ioo_subset_Icc_self ht⟩

/-- Simultaneous reversal carries the original interior equation to the
reflected interior equation. -/
theorem eventually_halfStripReflection_cr_interior {l l' : Filter ℝ}
    {u : ℝ × ℝ → M} (J : SmoothAlmostComplexStructure I M)
    (hneg : Tendsto (fun s : ℝ ↦ -s) l' l)
    (hcr : ∀ᶠ s : ℝ in l, ∀ t ∈ Ioo (0 : ℝ) 1,
      mfderiv P I u (s, t) (0, 1) = J (u (s, t)) (mfderiv P I u (s, t) (1, 0))) :
    ∀ᶠ s : ℝ in l', ∀ t ∈ Ioo (0 : ℝ) 1,
      mfderiv P I (u ∘ R) (s, t) (0, 1) =
        J ((u ∘ R) (s, t)) (mfderiv P I (u ∘ R) (s, t) (1, 0)) := by
  filter_upwards [hneg.eventually hcr] with s hs
  intro t ht
  apply reflected_cr J (u (R (s, t))) (mfderiv_comp_halfStripReflection (I := I) u (s := s) ht)
  rw [halfStripReflection_apply]
  exact hs (1 - t) (halfStripReflection_time_mem_interior ht)

/-- The same transport holds on the closed width with the actual
within-strip derivative. -/
theorem eventually_halfStripReflection_cr_closed {l l' : Filter ℝ}
    {u : ℝ × ℝ → M} (J : SmoothAlmostComplexStructure I M)
    (hneg : Tendsto (fun s : ℝ ↦ -s) l' l)
    (hcr : ∀ᶠ s : ℝ in l, ∀ t ∈ T,
      mfderivWithin P I u S (s, t) (0, 1) = J (u (s, t)) (mfderivWithin P I u S (s, t) (1, 0))) :
    ∀ᶠ s : ℝ in l', ∀ t ∈ T,
      mfderivWithin P I (u ∘ R) S (s, t) (0, 1) =
        J ((u ∘ R) (s, t)) (mfderivWithin P I (u ∘ R) S (s, t) (1, 0)) := by
  filter_upwards [hneg.eventually hcr] with s hs
  intro t ht
  have hd := mfderivWithin_comp_halfStripReflection (I := I) u (z := (s, t)) ⟨mem_univ _, ht⟩
  apply reflected_cr J (u (R (s, t))) hd
  rw [halfStripReflection_apply]
  exact hs (1 - t) (halfStripReflection_time_mem ht)

variable [T2Space M]

/-- The actual interior equation on a negative tail extends to both original
boundary edges. -/
theorem eventually_negativeHalfStrip_cr_closed {a : ℝ} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn P I ∞ u (Iic (-a) ×ˢ T)) (J : SmoothAlmostComplexStructure I M)
    (hcr : ∀ᶠ s : ℝ in atBot, ∀ t ∈ Ioo (0 : ℝ) 1,
      mfderiv P I u (s, t) (0, 1) = J (u (s, t)) (mfderiv P I u (s, t) (1, 0))) :
    ∀ᶠ s : ℝ in atBot, ∀ t ∈ T,
      mfderivWithin P I u S (s, t) (0, 1) =
        J (u (s, t)) (mfderivWithin P I u S (s, t) (1, 0)) := by
  have hTop := eventually_halfStrip_cr_closed (contMDiffOn_comp_halfStripReflection hu) J
    (eventually_halfStripReflection_cr_interior J tendsto_neg_atTop_atBot hcr)
  have hBot := eventually_halfStripReflection_cr_closed J tendsto_neg_atBot_atTop hTop
  have heq : (u ∘ R) ∘ R = u := funext fun z ↦ congrArg u (halfStripReflection_involutive z)
  rwa [heq] at hBot

end JainFirst.Floer.V4

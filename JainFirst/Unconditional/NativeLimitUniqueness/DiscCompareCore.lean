module

public import JainFirst.Unconditional.NativeLimitUniqueness.DiscCompactConvergence
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing two physical disc rescalings

Compact convergence of the two rescalings and a bound on their centres in
units of the sum of their scales force a positive affine change of the
half-plane coordinate.  The normalization uses a compact pair
`(ε₂/(ε₁+ε₂), signedCentreDifference/(ε₁+ε₂))`.  Either endpoint value of
the first coordinate would make one of the two limiting discs constant.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- The source of a boundary bubble, including its boundary line. -/
def comparisonHalfPlane : Set ℂ := {z | 0 ≤ z.im}

/-- The physical inward boundary chart.  The native adapter identifies
this literal formula with `StripCompactness.boundaryAffine`. -/
def comparisonBoundaryAffine (upper : Bool) (a ε : ℝ) (z : ℂ) : ℂ :=
  if upper then (a : ℂ) + Complex.I - (ε : ℂ) * z else (a : ℂ) + (ε : ℂ) * z

local notation "HP" => comparisonHalfPlane

/-- The literal transition between two inward oriented boundary charts. -/
theorem comparisonBoundaryAffine_change_scale (upper : Bool) (a b ε δ : ℝ) (hε : ε ≠ 0) (z : ℂ) :
    comparisonBoundaryAffine upper a ε
      (((δ / ε : ℝ) : ℂ) * z +
        (((if upper then -(b - a) else b - a) / ε : ℝ) : ℂ)) =
      comparisonBoundaryAffine upper b δ z := by
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  cases upper <;> simp only [comparisonBoundaryAffine, Bool.false_eq_true, ite_false, ite_true]
    <;> push_cast <;> field_simp <;> ring

section Values

variable {M : Type*} [MetricSpace M]
  {u : ℕ → ℂ → M} {v₁ v₂ : ℂ → M}
  {a b ε δ : ℕ → ℝ} {upper : Bool}

/-- A finite nonnegative scale ratio and a finite signed centre ratio
identify the two actual limiting maps, including the boundary line. -/
theorem disc_rescaled_limits_eq_of_ratios
    (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 < δ n)
    (h₁ : ∀ K : Set ℂ, IsCompact K → K ⊆ HP →
      TendstoUniformlyOn (fun n z ↦ u n (comparisonBoundaryAffine upper (a n) (ε n) z)) v₁ atTop K)
    (h₂ : ∀ K : Set ℂ, IsCompact K → K ⊆ HP →
      TendstoUniformlyOn (fun n z ↦ u n (comparisonBoundaryAffine upper (b n) (δ n) z)) v₂ atTop K)
    (hv₁ : ContinuousOn v₁ HP)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {r d : ℝ} (hr : 0 ≤ r)
    (hscale : Tendsto (fun n ↦ δ (σ n) / ε (σ n)) atTop (𝓝 r))
    (hnode : Tendsto (fun n ↦
      (if upper then -(b (σ n) - a (σ n)) else b (σ n) - a (σ n)) / ε (σ n))
      atTop (𝓝 d)) :
    ∀ z ∈ HP, v₂ z = v₁ ((r : ℂ) * z + (d : ℂ)) := by
  intro z hz
  let t (n : ℕ) : ℂ := ((δ (σ n) / ε (σ n) : ℝ) : ℂ) * z +
    (((if upper then -(b (σ n) - a (σ n)) else b (σ n) - a (σ n)) /
      ε (σ n) : ℝ) : ℂ)
  have hlimit : Tendsto t atTop (𝓝 ((r : ℂ) * z + (d : ℂ))) :=
    (hscale.ofReal.mul_const z).add hnode.ofReal
  have ht (n : ℕ) : t n ∈ HP := by
    change 0 ≤ (t n).im
    dsimp [t]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact mul_nonneg (div_nonneg (hδ _).le (hε _).le) hz
  have hpoint : (r : ℂ) * z + (d : ℂ) ∈ HP := by
    change 0 ≤ ((r : ℂ) * z + (d : ℂ)).im
    simpa using mul_nonneg hr hz
  have hwithin := tendsto_nhdsWithin_iff.2 ⟨hlimit, Eventually.of_forall ht⟩
  have hmixed := mixedValues_of_compact_closed
    (isClosed_le continuous_const Complex.continuous_im) h₁ hv₁ _ hpoint
  have hfirst := hmixed.comp (hσ.tendsto_atTop.prodMk hwithin)
  have hsecond := ((h₂ {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
    (mem_singleton z)).comp hσ.tendsto_atTop
  have heq (n : ℕ) :
      comparisonBoundaryAffine upper (a (σ n)) (ε (σ n)) (t n) =
        comparisonBoundaryAffine upper (b (σ n)) (δ (σ n)) z :=
    comparisonBoundaryAffine_change_scale upper _ _ _ _ (hε _).ne' z
  exact tendsto_nhds_unique hsecond (hfirst.congr fun n ↦ congrArg (u (σ n)) (heq n))

/-- Two nonconstant limits of actual boundary rescalings differ by a
positive real affine coordinate change whenever their physical centres
stay within a bounded multiple of the sum of their scales.  The proof
allows arbitrary relative scale drift before extracting the comparison. -/
theorem disc_rescaled_limits_positive_affine
    (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 < δ n)
    (h₁ : ∀ K : Set ℂ, IsCompact K → K ⊆ HP →
      TendstoUniformlyOn (fun n z ↦ u n (comparisonBoundaryAffine upper (a n) (ε n) z)) v₁ atTop K)
    (h₂ : ∀ K : Set ℂ, IsCompact K → K ⊆ HP →
      TendstoUniformlyOn (fun n z ↦ u n (comparisonBoundaryAffine upper (b n) (δ n) z)) v₂ atTop K)
    (hv₁ : ContinuousOn v₁ HP) (hv₂ : ContinuousOn v₂ HP)
    (hnc₁ : ∃ z ∈ HP, ∃ z' ∈ HP, v₁ z ≠ v₁ z')
    (hnc₂ : ∃ z ∈ HP, ∃ z' ∈ HP, v₂ z ≠ v₂ z')
    {C : ℝ}
    (hbound : ∀ᶠ n in atTop, |b n - a n| ≤ C * (ε n + δ n)) :
    ∃ r > (0 : ℝ), ∃ d : ℝ, ∀ z ∈ HP, v₂ z = v₁ ((r : ℂ) * z + (d : ℂ)) := by
  let α (n : ℕ) := δ n / (ε n + δ n)
  let β (n : ℕ) := (if upper then -(b n - a n) else b n - a n) / (ε n + δ n)
  have hsum (n : ℕ) : 0 < ε n + δ n := add_pos (hε n) (hδ n)
  have hαmem (n : ℕ) : α n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (hδ n).le (hsum n).le, ?_⟩
    exact (div_le_one (hsum n)).2 (le_add_of_nonneg_left (hε n).le)
  have hβmem : ∀ᶠ n in atTop, β n ∈ Icc (-C) C := by
    filter_upwards [hbound] with n hn
    apply abs_le.1
    have habs : |if upper then -(b n - a n) else b n - a n| = |b n - a n| := by
      cases upper <;> simp [abs_sub_comm]
    change |(if upper then -(b n - a n) else b n - a n) / (ε n + δ n)| ≤ C
    rw [abs_div, habs, abs_of_pos (hsum n)]
    exact (div_le_iff₀ (hsum n)).2 hn
  have hfreq : ∃ᶠ n in atTop, (α n, β n) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-C) C :=
    (hβmem.mono fun n hn ↦ ⟨hαmem n, hn⟩).frequently
  obtain ⟨p, hp, σ, hσ, hpLim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hfreq
  have hα : Tendsto (fun n ↦ α (σ n)) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hpLim
  have hβ : Tendsto (fun n ↦ β (σ n)) atTop (𝓝 p.2) :=
    (continuous_snd.tendsto p).comp hpLim
  have hrat (n : ℕ) : α n / (1 - α n) = δ n / ε n := by
    dsimp [α]
    field_simp [(hε n).ne', (hsum n).ne']
    ring
  have hoff (n : ℕ) : β n / (1 - α n) =
      (if upper then -(b n - a n) else b n - a n) / ε n := by
    dsimp [α, β]
    field_simp [(hε n).ne', (hsum n).ne']
    ring
  have hratRev (n : ℕ) : (1 - α n) / α n = ε n / δ n := by
    dsimp [α]
    field_simp [(hδ n).ne', (hsum n).ne']
    ring
  have hoffRev (n : ℕ) : -β n / α n =
      (if upper then -(a n - b n) else a n - b n) / δ n := by
    dsimp [α, β]
    cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      <;> field_simp [(hδ n).ne', (hsum n).ne'] <;> ring
  have hp0 : p.1 ≠ 0 := by
    intro hp0
    have hden : 1 - p.1 ≠ 0 := by rw [hp0]; norm_num
    have hscale := (hα.div (tendsto_const_nhds.sub hα) hden).congr fun n ↦ hrat (σ n)
    have hnode := (hβ.div (tendsto_const_nhds.sub hα) hden).congr fun n ↦ hoff (σ n)
    rw [hp0] at hscale hnode
    simp only [sub_zero, div_one] at hscale hnode
    have hid := disc_rescaled_limits_eq_of_ratios hε hδ h₁ h₂ hv₁ hσ
      (le_refl (0 : ℝ)) hscale hnode
    obtain ⟨z, hz, z', hz', hne⟩ := hnc₂
    apply hne
    have hzv := hid z hz
    have hzv' := hid z' hz'
    simp only [Complex.ofReal_zero, zero_mul, zero_add] at hzv hzv'
    exact hzv.trans hzv'.symm
  have hp1 : p.1 ≠ 1 := by
    intro hp1
    have hden : p.1 ≠ 0 := by rw [hp1]; norm_num
    have hscale := ((tendsto_const_nhds.sub hα).div hα hden).congr fun n ↦ hratRev (σ n)
    have hnode := (hβ.neg.div hα hden).congr fun n ↦ hoffRev (σ n)
    rw [hp1] at hscale hnode
    simp only [sub_self, div_one] at hscale hnode
    have hid := disc_rescaled_limits_eq_of_ratios hδ hε h₂ h₁ hv₂ hσ
      (le_refl (0 : ℝ)) hscale hnode
    obtain ⟨z, hz, z', hz', hne⟩ := hnc₁
    apply hne
    have hzv := hid z hz
    have hzv' := hid z' hz'
    simp only [Complex.ofReal_zero, zero_mul, zero_add] at hzv hzv'
    exact hzv.trans hzv'.symm
  have hapos : 0 < p.1 := lt_of_le_of_ne hp.1.1 hp0.symm
  have halt : p.1 < 1 := lt_of_le_of_ne hp.1.2 hp1
  have hdenpos : 0 < 1 - p.1 := sub_pos.2 halt
  have hscale := (hα.div (tendsto_const_nhds.sub hα) hdenpos.ne').congr fun n ↦ hrat (σ n)
  have hnode := (hβ.div (tendsto_const_nhds.sub hα) hdenpos.ne').congr fun n ↦ hoff (σ n)
  refine ⟨p.1 / (1 - p.1), div_pos hapos hdenpos, p.2 / (1 - p.1), ?_⟩
  exact disc_rescaled_limits_eq_of_ratios hε hδ h₁ h₂ hv₁ hσ
    (div_nonneg hapos.le hdenpos.le) hscale hnode

end Values

end JainFirst.Unconditional.NativeLimitUniqueness

module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentReadback
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement

/-! Simultaneous exact signs of the actual physical plane scales.
A positive absolute-radius sample is a true signed raw chart ray and
both rays converge to the existing plane mark at infinity. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "aff" => StableExtraction.planeRescale

/-- All finitely many literal plane chart scale signs stabilize on one
strict selection of the original indices. No chart is reparametrized
or replaced. -/
theorem exists_common_native_plane_scale_orientation
    {ι : Type*} [Fintype ι] {origin : ℕ → ℕ} (hOrigin : StrictMono origin)
    (r : ι → ℕ → ℝ) (hr : ∀ i, ∀ᶠ n in atTop, r i n ≠ 0) :
    ∃ (τ : ℕ → ℕ) (χ : ι → ℝ), StrictMono τ ∧ StrictMono (origin ∘ τ) ∧
      (∀ i, χ i = 1 ∨ χ i = -1) ∧
      ∀ i, ∀ᶠ n in atTop, |r i (τ n)| = χ i * r i (τ n) := by
  classical
  let P (i : ι) (ψ : ℕ → ℕ) : Prop :=
    ∃ χ : ℝ, (χ = 1 ∨ χ = -1) ∧ ∀ᶠ n in atTop, |r i (ψ n)| = χ * r i (ψ n)
  have hStep (i : ι) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P i (ψ ∘ ψ') := by
    by_cases h : ∃ᶠ n in atTop, 0 < r i (ψ n)
    · obtain ⟨ψ',hψ',hPos⟩ := extraction_of_frequently_atTop h
      exact ⟨ψ',hψ',1,Or.inl rfl,Eventually.of_forall fun n ↦ by
        rw [Function.comp_apply,abs_of_pos (hPos n),one_mul]⟩
    · have hNonpos := not_frequently.1 h
      refine ⟨id,strictMono_id,-1,Or.inr rfl,?_⟩
      filter_upwards [hNonpos,hψ.tendsto_atTop.eventually (hr i)] with n hn hNZ
      have hNeg : r i (ψ n) < 0 := lt_of_le_of_ne (le_of_not_gt hn) hNZ
      simpa only [Function.comp_apply,id_eq,neg_one_mul] using abs_of_neg hNeg
  obtain ⟨τ,hτ,hAll⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset ι)) (P := P)
    (fun i _ ψ hψ ↦ hStep i ψ hψ) (fun _ _ _ _ hψ' h ↦ by
      obtain ⟨χ,hχ,hSign⟩ := h
      exact ⟨χ,hχ,hψ'.tendsto_atTop.eventually hSign⟩)
  choose χ hχ hSign using fun i ↦ hAll i (Finset.mem_univ i)
  exact ⟨τ,χ,hτ,hOrigin.comp hτ,hχ,hSign⟩

/-- The selected positive or negative real ray tends to the same
compactified plane point at infinity. -/
theorem signed_native_plane_real_ray_cocompact {χ : ℝ} (hχ : χ = 1 ∨ χ = -1) :
    Tendsto (fun t : ℝ ↦ ((χ*t : ℝ) : ℂ)) atTop (cocompact ℂ) := by
  rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  have hAbs : |χ| = 1 := by rcases hχ with rfl|rfl <;> norm_num
  apply tendsto_atTop_mono _ tendsto_id
  intro t
  change t ≤ ‖((χ*t : ℝ) : ℂ)‖
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,hAbs,one_mul]
  exact le_abs_self _

/-- An original absolute-width ray sample is exactly a raw signed
affine sample after the common sign selection. At large parameters it
avoids every finite exceptional point; its limit as the ray parameter
goes to infinity is the original chart's existing mark. -/
theorem native_plane_abs_width_real_ray_to_existing_mark
    {M : Type*} [PseudoMetricSpace M] {u : ℕ → ℂ → M}
    {child : ℂ → M} {q : M} {c : ℕ → ℂ} {r : ℕ → ℝ} {F : Finset ℂ}
    {χ : ℝ} (hχ : χ = 1 ∨ χ = -1)
    (hScale : ∀ᶠ n in atTop, |r n| = χ*r n)
    (hVals : TendstoLocallyUniformlyOn (fun n ↦ u n ∘ aff (c n) (r n)) child atTop ((F : Set ℂ)ᶜ))
    (hInf : Tendsto child (cocompact ℂ) (𝓝 q)) :
    Tendsto (fun R : ℝ ↦ child ((χ*R : ℝ) : ℂ)) atTop (𝓝 q) ∧
      ∃ R₀ : ℝ, ∀ R ≥ R₀,
        Tendsto (fun n ↦ u n (c n + ((|r n| * R : ℝ) : ℂ))) atTop (𝓝 (child ((χ*R : ℝ) : ℂ))) := by
  refine ⟨hInf.comp (signed_native_plane_real_ray_cocompact hχ),?_⟩
  have hAbs : |χ| = 1 := by rcases hχ with rfl|rfl <;> norm_num
  obtain ⟨B,hB⟩ := F.finite_toSet.isCompact.isBounded.subset_closedBall (0 : ℂ)
  let R₀ := max B 0 + 1
  refine ⟨R₀,?_⟩
  intro R hR
  have hRpos : 0 < R := (show 0 < R₀ by dsimp [R₀]; linarith [le_max_right B 0]).trans_le hR
  have hClean : ((χ*R : ℝ) : ℂ) ∈ (F : Set ℂ)ᶜ := by
    intro h
    have hN := mem_closedBall_zero_iff.1 (hB h)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,hAbs,one_mul,abs_of_pos hRpos] at hN
    dsimp [R₀] at hR
    linarith [le_max_left B 0]
  refine (hVals.tendsto_at hClean).congr' ?_
  filter_upwards [hScale] with n hn
  change u n (aff (c n) (r n) ((χ*R : ℝ) : ℂ)) = u n (c n + ((|r n| * R : ℝ) : ℂ))
  apply congrArg (u n)
  rw [show aff (c n) (r n) ((χ*R : ℝ) : ℂ) = c n + ((r n*(χ*R) : ℝ) : ℂ) by
    simp only [StableExtraction.planeRescale,Complex.real_smul,Complex.ofReal_mul]]
  rw [hn]
  congr 2
  ring

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_native_plane_scale_orientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_native_plane_scale_orientation

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.signed_native_plane_real_ray_cocompact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.signed_native_plane_real_ray_cocompact

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_plane_abs_width_real_ray_to_existing_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_plane_abs_width_real_ray_to_existing_mark

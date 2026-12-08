module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestConstruction

/-! Pairwise separation of the actual packed charts supplies the
inner and marked-ancestor cases of an old-band fence directly.
Only distant centres require the finite occupied-band selection. -/

@[expose] public noncomputable section

open Complex Filter Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

private theorem native_distant_width_small
    {v : ℕ → ℂ} {s t : ℕ → ℝ}
    (hs : ∀ᶠ n in atTop, s n ≠ 0)
    (hFar : Tendsto (fun n ↦ ‖v n‖ / max |s n| |t n|) atTop atTop) :
    (∀ᶠ n in atTop, 0 < ‖v n‖) ∧ Tendsto (fun n ↦ |t n|/‖v n‖) atTop (𝓝 0) := by
  have hP : ∀ᶠ n in atTop, 0 < ‖v n‖ := by
    filter_upwards [hFar.eventually_ge_atTop (1 : ℝ),hs] with n hn hnz
    have hpos : 0 < max |s n| |t n| := (abs_pos.2 hnz).trans_le (le_max_left _ _)
    exact hpos.trans_le (by simpa only [one_mul] using ((le_div_iff₀ hpos).1 hn))
  have hT : Tendsto (fun n ↦ max |s n| |t n| / ‖v n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_atTop_zero.comp hFar
  exact ⟨hP,squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) (norm_nonneg _))
    (Eventually.of_forall fun _ ↦ div_le_div_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) hT⟩

/-- Derive the four original-chart roles for a signed boundary band.
Distant charts are classified only by where their actual centres lie
on the finite radial ordering. Control of their widths follows from
the pairwise separation of the already selected packing. -/
theorem native_old_centres_four_roles_on_band
    {J : Type*} {c : J → ℕ → ℂ} {r : J → ℕ → ℝ} {Z : J → Finset ℂ}
    (inner : J) {d ρ : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hNZ : ∀ i, ∀ᶠ n in atTop, r i n ≠ 0)
    (hPair : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAnc : ∀ j, NativeAffineParent c r Z inner j →
      ∃ γ > 0, ∀ᶠ n in atTop, γ*ρ n ≤ |r j n|)
    (F : Finset ℂ)
    (hDistant : ∀ j,
      Tendsto (fun n ↦ dist (c inner n) (c j n) / max |r inner n| |r j n|) atTop atTop →
      (∃ A : ℝ, ∀ᶠ n in atTop, ‖c j n-c inner n‖ ≤ A*|r inner n|) ∨
      (∃ q ∈ F, Tendsto (fun n ↦ (c j n-c inner n)/(d n : ℂ)) atTop (𝓝 q)) ∨
      (∃ γ > 0, ∀ᶠ n in atTop, γ*ρ n ≤ ‖c j n-c inner n‖)) :
    ∀ j,
      (∃ A R : ℝ, (∀ᶠ n in atTop, ‖c j n-c inner n‖ ≤ A*|r inner n|) ∧
        (∀ᶠ n in atTop, |r j n| ≤ R*|r inner n|)) ∨
      (∃ q ∈ F, Tendsto (fun n ↦ (c j n-c inner n)/(d n : ℂ)) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ r j n/d n) atTop (𝓝 0)) ∨
      (∃ q ∈ Z j, ∃ γ > 0,
        Tendsto (fun n ↦ (c inner n-c j n)/(r j n : ℂ)) atTop (𝓝 q) ∧
        (∀ᶠ n in atTop, γ*ρ n ≤ |r j n|)) ∨
      (∃ γ > 0, (∀ᶠ n in atTop, 0 < ‖c j n-c inner n‖) ∧
        (∀ᶠ n in atTop, γ*ρ n ≤ ‖c j n-c inner n‖) ∧
        Tendsto (fun n ↦ |r j n|/‖c j n-c inner n‖) atTop (𝓝 0)) := by
  intro j
  by_cases hj : j = inner
  · subst j
    exact Or.inl ⟨0,1,Eventually.of_forall fun n ↦ by simp,
      Eventually.of_forall fun n ↦ by simp⟩
  rcases hPair j (Ne.symm hj) with hFar | ⟨q,hq,hqT,hSc⟩ | ⟨q,hq,hqT,hSc⟩
  · have hNorm : Tendsto (fun n ↦ ‖c j n-c inner n‖ / max |r inner n| |r j n|) atTop atTop := by
      exact hFar.congr fun n ↦ by rw [← dist_eq_norm,dist_comm]
    obtain ⟨hPos,hOld⟩ := native_distant_width_small (hNZ inner) hNorm
    rcases hDistant j hFar with ⟨A,hA⟩ | ⟨q,hq,hqT⟩ | ⟨γ,hγ,hγD⟩
    · refine Or.inl ⟨A,A,hA,?_⟩
      filter_upwards [hA,hPos,hOld.eventually (Iio_mem_nhds zero_lt_one)] with n hn hp hw
      exact ((div_lt_iff₀ hp).1 hw |>.trans_eq (one_mul _)).le.trans hn
    · refine Or.inr (Or.inl ⟨q,hq,hqT,?_⟩)
      have hdNorm : Tendsto (fun n ↦ ‖c j n-c inner n‖/d n) atTop (𝓝 ‖q‖) :=
        hqT.norm.congr fun n ↦ by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd n)]
      have hm := hOld.mul hdNorm
      rw [zero_mul] at hm
      apply tendsto_zero_iff_norm_tendsto_zero.2
      refine hm.congr' ?_
      filter_upwards [hPos] with n hn
      rw [Real.norm_eq_abs,abs_div,abs_of_pos (hd n)]
      field_simp [hn.ne']
    · exact Or.inr (Or.inr (Or.inr ⟨γ,hγ,hPos,hγD,hOld⟩))
  · have hPar : NativeAffineParent c r Z j inner := ⟨q,hq,hqT,hSc⟩
    obtain ⟨A,_,hA⟩ := nativeAffineParent_eventual_distance hPar (hNZ inner)
    have hS : Tendsto (fun n ↦ r j n/r inner n) atTop (𝓝 0) := hSc
    have hAbs := hS.abs
    rw [abs_zero] at hAbs
    refine Or.inl ⟨A,1,hA.mono (fun n hn ↦ by simpa only [dist_eq_norm] using hn),?_⟩
    filter_upwards [hNZ inner,hAbs.eventually (Iio_mem_nhds zero_lt_one)] with n hn hR
    rw [abs_div] at hR
    exact ((div_lt_iff₀ (abs_pos.2 hn)).1 hR).le
  · have hPar : NativeAffineParent c r Z inner j := ⟨q,hq,hqT,hSc⟩
    obtain ⟨γ,hγ,hWidth⟩ := hAnc j hPar
    exact Or.inr (Or.inr (Or.inl ⟨q,hq,γ,hγ,hqT,hWidth⟩))


variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : Floer.ContinuationData form}
  {lower upper : Floer.ChordInterval → Set M} {input output : C(Floer.ChordInterval,M)}
  {u : ℕ → Floer.ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}

/-- The outer width only has to fit in the actual nearest parent's
width (or the child is a root and there is no represented ancestor).
All other ancestors then satisfy the same lower width bound. -/
theorem native_ancestor_outer_width_of_nearest_bound
    {i : Fin N} {ρ : ℕ → ℝ}
    (hCases : (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) ∨
       ∃ j, immediateNativeAncestor P i j ∧
         ∃ γ > 0, ∀ᶠ n in atTop, γ*ρ n ≤ |P.scale j n|) :
    ∀ k, NativeAffineParent P.center P.scale P.attachment i k →
      ∃ γ > 0, ∀ᶠ n in atTop, γ*ρ n ≤ |P.scale k n| := by
  intro k hk
  rcases hCases with hRoot | ⟨j,hNear,γ,hγ,hw⟩
  · exact False.elim (hRoot ⟨k,hk⟩)
  · by_cases he : k = j
    · subst k
      exact ⟨γ,hγ,hw⟩
    obtain ⟨_,_,_,hS⟩ := hNear.2 k hk he
    have hLim : Tendsto (fun n ↦ P.scale j n/P.scale k n) atTop (𝓝 0) := hS
    have hAbs := hLim.abs
    rw [abs_zero] at hAbs
    refine ⟨γ,hγ,?_⟩
    filter_upwards [hw,P.scale_nonzero k,hAbs.eventually (Iio_mem_nhds zero_lt_one)] with n hn hNZ hsmall
    rw [abs_div] at hsmall
    have hle : |P.scale j n| ≤ |P.scale k n| := by
      simpa only [one_mul] using ((div_lt_iff₀ (abs_pos.2 hNZ)).1 hsmall).le
    exact hn.trans hle

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_old_centres_four_roles_on_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_old_centres_four_roles_on_band


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_ancestor_outer_width_of_nearest_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_ancestor_outer_width_of_nearest_bound

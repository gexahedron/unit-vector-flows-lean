module

public import JainFirst.Unconditional.ContinuationBubbles.FiniteRadialBandsRepresentatives

/-! A true radial gap, or an occupied band with its actual finite
intrusions, controls the physical old trim union. An old larger
ancestor may have comparable centre distance but is not an intrusion:
its own marked hole, rather than any invented separation, handles it. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

/-- Positive radial scales for a finite family of actual chart centre
distances. The vanishing inner radius is merely a floor, so an
occupied nonzero lens band still records the literal distance. -/
def nativeRadialDistance {J : Type*} (a : J → ℕ → ℂ) (inner j : J)
    (floor : ℕ → ℝ) (n : ℕ) : ℝ :=
  max (dist (a inner n) (a j n)) (floor n)

theorem nativeRadialDistance_pos {J : Type*} (a : J → ℕ → ℂ) (inner j : J)
    {floor : ℕ → ℝ} (hf : ∀ᶠ n in atTop, 0 < floor n) :
    ∀ᶠ n in atTop, 0 < nativeRadialDistance a inner j floor n :=
  hf.mono fun _ hn ↦ hn.trans_le (le_max_right _ _)

/-- A genuine finite nonzero intrusive lens point gives the exact
positive comparable radius of that occupied band. Taking the inner
floor does not change its limiting norm. -/
theorem native_radialDistance_of_intrusive {J : Type*}
    {a : J → ℕ → ℂ} {inner j : J} {d floor : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hf : RadialBelow floor d) {q : ℂ}
    (hQ : Tendsto (fun n ↦ (a j n-a inner n)/(d n : ℂ)) atTop (𝓝 q)) :
    Tendsto (fun n ↦ nativeRadialDistance a inner j floor n / d n) atTop (𝓝 ‖q‖) := by
  have hNorm : Tendsto (fun n ↦ dist (a inner n) (a j n)/d n) atTop (𝓝 ‖q‖) :=
    hQ.norm.congr fun n ↦ by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd n),← dist_eq_norm,dist_comm]
  have h := hNorm.max hf
  rw [max_eq_left (norm_nonneg q)] at h
  exact h.congr fun n ↦ max_div_div_right (hd n).le _ _

/-- When every old radial distance is either below or above a true
gap, any finite old intrusion in that lens is the collapsed origin.
Larger ancestors are still certified by their actual marked holes. -/
theorem finite_radial_gap_intrusion_only_zero {J : Type*}
    {a : J → ℕ → ℂ} {inner j : J} {d floor : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hf : RadialBelow floor d)
    (hGap : RadialBelow (nativeRadialDistance a inner j floor) d ∨
      RadialBelow d (nativeRadialDistance a inner j floor))
    {q : ℂ} (hQ : Tendsto (fun n ↦ (a j n-a inner n)/(d n : ℂ)) atTop (𝓝 q)) :
    q = 0 := by
  have hNorm := native_radialDistance_of_intrusive hd hf hQ
  by_contra hNZ
  have hComp : RadialComparable (nativeRadialDistance a inner j floor) d :=
    ⟨‖q‖,norm_pos_iff.2 hNZ,hNorm⟩
  rcases hGap with hs | hs
  · exact hs.not_comparable hComp
  · exact hs.not_comparable (radialComparable_symm hComp)

/-- On one common refinement, a genuinely unoccupied radial gap needs
no old intrusion holes except the collapsed inner origin. Every
compact annular test off zero lies outside all fixed represented
physical trims, hence can feed the existing growing residual lemma. -/
theorem intermediate_lens_actual_gap_trim_avoidance
    {J : Type*} [Fintype J]
    (a : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) {d floor : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hr : ∀ j n, r j n ≠ 0)
    (hS : ∀ j, IsClosed (S j)) (hInner : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (hPair : ∀ j, inner ≠ j → BubbleChartPair a r Z inner j)
    (hAdjacent : ∀ j p, p ∈ Z j →
      Tendsto (fun n ↦ (a inner n-a j n)/(r j n : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0))
    (hf : RadialBelow floor d)
    (hGap : ∀ j, RadialBelow (nativeRadialDistance a inner j floor) d ∨
      RadialBelow d (nativeRadialDistance a inner j floor)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ B : Set ℂ, IsCompact B → (0 : ℂ) ∉ B → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (a inner (τ n)) (d (τ n)) B)
          (⋃ j, physicalBubbleFootprint (a j (τ n)) (r j (τ n)) (trimmedBubbleDomain (S j) (Z j) m)) := by
  obtain ⟨τ,points,F,hτ,hPts,hF,hAvoid⟩ :=
    intermediate_lens_common_old_trim_avoidance a r S Z inner hd hr hS hInner hPair hAdjacent
  have hT := hτ.tendsto_atTop
  have hZero (z : ℂ) (hz : z ∈ F) : z = 0 := by
    obtain ⟨j,hj⟩ := (hF z).1 hz
    have hPoint (q : ℂ)
        (h : IntermediateLensOldChart (a inner ∘ τ) (a j ∘ τ) (d ∘ τ) (r j ∘ τ) (Z j) (some q)) :
        Tendsto (fun n ↦ (a j (τ n)-a inner (τ n))/(d (τ n) : ℂ)) atTop (𝓝 q) := by
      cases h with
      | intrusive _ hq _ => exact hq
    have hOld := hPts j
    rw [hj] at hOld
    have hG : RadialBelow (nativeRadialDistance (fun k ↦ a k ∘ τ) inner j (floor ∘ τ)) (d ∘ τ) ∨
        RadialBelow (d ∘ τ) (nativeRadialDistance (fun k ↦ a k ∘ τ) inner j (floor ∘ τ)) :=
      (hGap j).imp (fun h ↦ h.comp hT) (fun h ↦ h.comp hT)
    exact finite_radial_gap_intrusion_only_zero (fun n ↦ hd (τ n)) (hf.comp hT) hG (hPoint z hOld)
  refine ⟨τ,hτ,fun B hB h0 m ↦ hAvoid B hB (Set.disjoint_left.2 ?_) m⟩
  intro x hx hxF
  exact h0 (hZero x hxF ▸ hx)

/-- At an occupied lens, every nonzero removed point has a literal
old physical centre in that occupied radial band. This is the actual
finite F passed to the finite-hole bypass proof, not a chosen
collection of convenient redactions of the neck. -/
theorem intermediate_lens_actual_occupied_intrusions
    {J : Type*} [Fintype J]
    (a : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) {d floor : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hr : ∀ j n, r j n ≠ 0)
    (hS : ∀ j, IsClosed (S j)) (hInner : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (hPair : ∀ j, inner ≠ j → BubbleChartPair a r Z inner j)
    (hAdjacent : ∀ j p, p ∈ Z j →
      Tendsto (fun n ↦ (a inner n-a j n)/(r j n : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0))
    (hf : RadialBelow floor d) :
    ∃ (τ : ℕ → ℕ) (F : Finset ℂ), StrictMono τ ∧
      (∀ q ∈ F, q ≠ 0 → ∃ j, RadialComparable
        (nativeRadialDistance a inner j floor ∘ τ) (d ∘ τ) ∧
        Tendsto (fun n ↦ (a j (τ n)-a inner (τ n))/(d (τ n) : ℂ)) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ r j (τ n)/d (τ n)) atTop (𝓝 0)) ∧
      ∀ B : Set ℂ, IsCompact B → Disjoint B (F : Set ℂ) → ∀ m : ℕ, ∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (a inner (τ n)) (d (τ n)) B)
          (⋃ j, physicalBubbleFootprint (a j (τ n)) (r j (τ n)) (trimmedBubbleDomain (S j) (Z j) m)) := by
  obtain ⟨τ,points,F,hτ,hPts,hF,hAvoid⟩ :=
    intermediate_lens_common_old_trim_avoidance a r S Z inner hd hr hS hInner hPair hAdjacent
  refine ⟨τ,F,hτ,?_,hAvoid⟩
  intro q hq hq0
  obtain ⟨j,hj⟩ := (hF q).1 hq
  have hOld := hPts j
  rw [hj] at hOld
  cases hOld with
  | intrusive _ hPt hSc =>
    refine ⟨j,⟨‖q‖,norm_pos_iff.2 hq0,?_⟩,hPt,hSc⟩
    exact native_radialDistance_of_intrusive (a := fun k ↦ a k ∘ τ) (inner := inner) (j := j)
      (d := d ∘ τ) (floor := floor ∘ τ) (fun n ↦ hd (τ n))
      (hf.comp hτ.tendsto_atTop) hPt

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_radialDistance_of_intrusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_radialDistance_of_intrusive

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_actual_gap_trim_avoidance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_actual_gap_trim_avoidance

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_actual_occupied_intrusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_actual_occupied_intrusions

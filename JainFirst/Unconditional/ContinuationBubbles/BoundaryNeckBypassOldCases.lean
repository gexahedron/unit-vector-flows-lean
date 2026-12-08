module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassOldEnvelopes
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassBandGeometry
import all JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassOldEnvelopes

/-! The three required old-core envelopes are consequences of actual old
centre/width relations, not additional smallness claims for the original
density. An ancestor's true deleted marked ball is used before comparing
widths. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

theorem PhysicalAffinePacking.signedBoundary_old_trim_cases
    (P : PhysicalAffinePacking u δ N) (top : Bool) (s : R2)
    (shift : ℕ → ℝ) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    {c : ℕ → ℂ} {ε d ρ : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (hρ : ∀ n, 0 ≤ ρ n)
    (F : Finset ℂ) :
    let a (i : Fin N) (n : ℕ) := boundarySourceAffineInv top s (L (P.center i (τ n)-(shift n : ℂ)))
    let b (i : Fin N) (n : ℕ) := if top then -P.scale i (τ n) else P.scale i (τ n)
    let old (k : ℕ) (i : Fin N) (n : ℕ) := StripCompactness.affineFootprint
      (a i n) (b i n) (trimmedBubbleDomain (P.domain i) (P.attachment i) k)
    (∀ i,
      (∃ A R : ℝ, (∀ᶠ n in atTop, ‖a i n-c n‖ ≤ A*ε n) ∧ (∀ᶠ n in atTop, |b i n| ≤ R*ε n)) ∨
      (∃ q ∈ F, Tendsto (fun n ↦ (a i n-c n)/(d n : ℂ)) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ b i n/d n) atTop (𝓝 0)) ∨
      (∃ q ∈ P.attachment i, ∃ γ > 0,
        Tendsto (fun n ↦ (c n-a i n)/(b i n : ℂ)) atTop (𝓝 q) ∧
        (∀ᶠ n in atTop, γ*ρ n ≤ |b i n|)) ∨
      (∃ γ > 0, (∀ᶠ n in atTop, 0 < ‖a i n-c n‖) ∧
        (∀ᶠ n in atTop, γ*ρ n ≤ ‖a i n-c n‖) ∧
        Tendsto (fun n ↦ |b i n|/‖a i n-c n‖) atTop (𝓝 0))) →
    ∃ α γ : ℕ → ℝ, (∀ k, 0 < γ k) ∧ ∀ k i,
      (∀ᶠ n in atTop, ∀ z ∈ old k i n, ‖z-c n‖ ≤ α k*ε n) ∨
      (∃ q ∈ F, Tendsto (fun n ↦ (a i n-c n)/(d n : ℂ)) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ b i n/d n) atTop (𝓝 0)) ∨
      (∀ᶠ n in atTop, ∀ z ∈ old k i n, γ k*ρ n ≤ ‖z-c n‖) := by
  classical
  dsimp only
  intro hClass
  let a (i : Fin N) (n : ℕ) := boundarySourceAffineInv top s (L (P.center i (τ n)-(shift n : ℂ)))
  let b (i : Fin N) (n : ℕ) := if top then -P.scale i (τ n) else P.scale i (τ n)
  let T (k : ℕ) (i : Fin N) := trimmedBubbleDomain (P.domain i) (P.attachment i) k
  let Old (k : ℕ) (i : Fin N) (n : ℕ) := StripCompactness.affineFootprint (a i n) (b i n) (T k i)
  have hB (i : Fin N) : ∀ᶠ n in atTop, b i n ≠ 0 := by
    have hh := hτ.tendsto_atTop.eventually (P.scale_nonzero i)
    cases top <;> simpa [b] using hh
  have hEach (k : ℕ) (i : Fin N) : ∃ A Γ : ℝ, 0 < Γ ∧
      ((∀ᶠ n in atTop, ∀ z ∈ Old k i n, ‖z-c n‖ ≤ A*ε n) ∨
      (∃ q ∈ F, Tendsto (fun n ↦ (a i n-c n)/(d n : ℂ)) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ b i n/d n) atTop (𝓝 0)) ∨
      (∀ᶠ n in atTop, ∀ z ∈ Old k i n, Γ*ρ n ≤ ‖z-c n‖)) := by
    have hTk : IsCompact (T k i) :=
      trimmedBubbleDomain_isCompact (P.domain_closed i) (P.attachment i) k
    rcases hClass i with ⟨A,R,hA,hR⟩ | hMid | ⟨q,hq,Γ,hΓ,hPt,hWidth⟩ | ⟨Γ,hΓ,hFar,hDist,hSc⟩
    · obtain ⟨A',hA'⟩ := native_old_neck_footprint_inner_envelope hTk.isBounded hε hA hR
      refine ⟨A',1,one_pos,Or.inl ?_⟩
      exact hA'.mono fun n hn z hz ↦ hn z (original_affineFootprint_eq_bubble_footprint _ _ _ ▸ hz)
    · exact ⟨1,1,one_pos,Or.inr (Or.inl hMid)⟩
    · let r : ℕ → ℝ := fun n ↦ if b i n ≠ 0 then b i n else 1
      have hr (n : ℕ) : r n ≠ 0 := by
        dsimp only [r]
        split
        · assumption
        · exact one_ne_zero
      have hrEq : ∀ᶠ n in atTop, r n = b i n := (hB i).mono fun _ hn ↦ ite_eq_left hn
      have hPt' : Tendsto (fun n ↦ (c n-a i n)/(r n : ℂ)) atTop (𝓝 q) :=
        hPt.congr' (hrEq.mono fun n hn ↦ by
          change (c n-a i n)/(b i n:ℂ) = (c n-a i n)/(r n:ℂ)
          rw [hn])
      have hWidth' : ∀ᶠ n in atTop, Γ*ρ n ≤ |r n| := by
        filter_upwards [hWidth,hrEq] with n hn he
        rwa [he]
      let η := 1/((k:ℝ)+1)
      have hη : 0 < η := by dsimp [η]; positivity
      have hDisj : Disjoint (T k i) (ball q η) :=
        trimmedBubbleDomain_disjoint_attachment_ball (P.domain i) (P.attachment i) k hq
      have hOut := native_old_ancestor_footprint_outer_envelope hη hΓ hr hPt' hDisj hWidth'
      refine ⟨1,η*Γ/2,by positivity,Or.inr (Or.inr ?_)⟩
      filter_upwards [hOut,hrEq] with n hn he z hz
      apply hn z
      rw [he,← original_affineFootprint_eq_bubble_footprint]
      exact hz
    · have hOut := native_old_distant_footprint_outer_envelope hTk.isBounded hΓ hFar hDist hSc
      refine ⟨1,Γ/2,half_pos hΓ,Or.inr (Or.inr ?_)⟩
      exact hOut.mono fun n hn z hz ↦ hn z (original_affineFootprint_eq_bubble_footprint _ _ _ ▸ hz)
  choose A Γ hΓ hCases using hEach
  have hUniform (k : ℕ) : ∃ α γ : ℝ, 0 < γ ∧ ∀ i, A k i ≤ α ∧ γ ≤ Γ k i := by
    have hA : ∀ᶠ α : ℝ in atTop, ∀ i, A k i ≤ α :=
      eventually_all.2 (fun i ↦ eventually_ge_atTop (A k i))
    obtain ⟨α,hAα⟩ := hA.exists
    have hG : ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ i, g ≤ Γ k i := by
      apply eventually_all.2
      intro i
      have hGi : ∀ᶠ g : ℝ in 𝓝 0, g < Γ k i := Iio_mem_nhds (hΓ k i)
      exact (hGi.filter_mono nhdsWithin_le_nhds).mono fun _ hz ↦ hz.le
    obtain ⟨γ,hGγ,hγ⟩ := (hG.and self_mem_nhdsWithin).exists
    exact ⟨α,γ,hγ,fun i ↦ ⟨hAα i,hGγ i⟩⟩
  choose α γ hγ hU using hUniform
  refine ⟨α,γ,hγ,fun k i ↦ ?_⟩
  rcases hCases k i with hIn | hMid | hOut
  · exact Or.inl (hIn.mono fun n hn z hz ↦
      (hn z hz).trans (mul_le_mul_of_nonneg_right (hU k i).1 (hε n)))
  · exact Or.inr (Or.inl hMid)
  · exact Or.inr (Or.inr (hOut.mono fun n hn z hz ↦
      (mul_le_mul_of_nonneg_right (hU k i).2 (hρ n)).trans (hn z hz)))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.signedBoundary_old_trim_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.signedBoundary_old_trim_cases

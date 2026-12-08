module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableAffine

/-! Retaining an original physical neck cut on a slower scale than the
cuts which detect charge makes every fixed compact subset of the
comparable half-plane, away from the collapsed origin, fit the same
chosen wider original window eventually. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StableExtraction
set_option autoImplicit false
set_option maxHeartbeats 3900000

theorem boundary_comparable_exhaustion_of_squared_radius_cuts
    {c : ℕ → ℂ} (hc : ∀ n, (c n).im = 0) {ε ρ d : ℕ → ℝ}
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n) (hd : ∀ n, 0 < d n)
    {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hInner : ∀ n : ℕ, ((n:ℝ)+1)^2 * ε n ≤ d n)
    (hOuter : ∀ n, d n ≤ b₀*ρ n/((n:ℝ)+1)^2)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQH : Q ⊆ boundaryHalfPlane \ {0}) :
    ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (d n)) Q
      (boundaryNeckHalfAnnulus (c n) (ε n*(2*((n:ℝ)+1))/4)
        (4*(ρ n*(b₀/(2*((n:ℝ)+1)))))) := by
  rcases Q.eq_empty_or_nonempty with hE|hNE
  · exact Eventually.of_forall fun n ↦ by subst Q; exact mapsTo_empty _ _
  obtain ⟨x,hx,hMin⟩ := hQ.exists_isMinOn hNE continuous_norm.continuousOn
  obtain ⟨y,hy,hMax⟩ := hQ.exists_isMaxOn hNE continuous_norm.continuousOn
  let m := ‖x‖
  let M := ‖y‖
  have hm : 0 < m := norm_pos_iff.mpr (fun h ↦ (hQH hx).2 (by simp [h]))
  have hBound (z : ℂ) (hz : z ∈ Q) : m ≤ ‖z‖ ∧ ‖z‖ ≤ M :=
    ⟨hMin hz,hMax hz⟩
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [hN.eventually_ge_atTop (1/m),hN.eventually_ge_atTop M] with n hnm hnM
  intro z hz
  let N := (n:ℝ)+1
  have hN₀ : 0 < N := by dsimp [N]; positivity
  have hNmul : 1 ≤ N*m := (div_le_iff₀ hm).1 hnm
  have hRlo : 1 ≤ N*‖z‖ := hNmul.trans (mul_le_mul_of_nonneg_left (hBound z hz).1 hN₀.le)
  have hRhi : ‖z‖ ≤ N := (hBound z hz).2.trans hnM
  have hr : ‖planeRescale (c n) (d n) z - c n‖ = d n * ‖z‖ := by
    simp [planeRescale,Real.norm_eq_abs,abs_of_pos (hd n)]
  have hIm : (planeRescale (c n) (d n) z).im = d n * z.im := by
    simp only [planeRescale,add_im,Complex.smul_im,smul_eq_mul,hc,zero_add]
  refine ⟨?_,?_,?_⟩
  · rw [hIm]
    exact mul_nonneg (hd n).le (hQH hz).1
  · change ε n*(2*N)/4 ≤ ‖planeRescale (c n) (d n) z - c n‖
    rw [hr]
    have hp : 0 ≤ ε n*N := mul_nonneg (hε n).le hN₀.le
    calc
      ε n*(2*N)/4 ≤ ε n*N := by nlinarith only [hp]
      _ = ε n*N*1 := by ring
      _ ≤ ε n*N*(N*‖z‖) := mul_le_mul_of_nonneg_left hRlo hp
      _ = (N^2*ε n)*‖z‖ := by ring
      _ ≤ d n*‖z‖ := mul_le_mul_of_nonneg_right (hInner n) (norm_nonneg _)
  · change ‖planeRescale (c n) (d n) z - c n‖ ≤ 4*(ρ n*(b₀/(2*N)))
    rw [hr]
    have hpos : 0 ≤ b₀*ρ n/N^2 := div_nonneg (mul_nonneg hb₀.le (hρ n).le) (sq_nonneg _)
    calc
      d n*‖z‖ ≤ (b₀*ρ n/N^2)*‖z‖ := mul_le_mul_of_nonneg_right (hOuter n) (norm_nonneg _)
      _ ≤ (b₀*ρ n/N^2)*N := mul_le_mul_of_nonneg_left hRhi hpos
      _ = b₀*ρ n/N := by field_simp [hN₀.ne']
      _ ≤ 2*(b₀*ρ n/N) := by linarith only [div_nonneg (mul_nonneg hb₀.le (hρ n).le) hN₀.le]
      _ = 4*(ρ n*(b₀/(2*N))) := by field_simp [hN₀.ne']; ring

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundary_comparable_exhaustion_of_squared_radius_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundary_comparable_exhaustion_of_squared_radius_cuts

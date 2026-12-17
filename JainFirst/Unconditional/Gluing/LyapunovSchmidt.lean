module

public import JainFirst.Unconditional.Gluing.StrongParametricNewton

/-!
# Gate 4, coverage (step 4): the Lyapunov–Schmidt reduction at a fixed gluing length

At a fixed gluing length `R`, the actual offset section `f = sec R` has a bounded right inverse
`Q` of its linearization `D` at the preglued strip and a Lipschitz remainder on a ball. This file
proves, for such abstract data, that the zeros of `f` near `0` are the graph of a Lipschitz map
`φ` over a ball in `ker D`:

* `exists_unique_zero_in_slice_of_lipschitz`: the Newton–Picard zero in the slice `range Q` for a
  **Lipschitz** remainder (the quadratic form of `exists_unique_zero_in_slice` does not survive
  a shift of the base point);
* `exists_lyapunovSchmidt`: for every `k ∈ ker D`, `‖k‖ ≤ κ`, a unique `φ k ∈ range Q`,
  `‖φ k‖ ≤ r`, with `f (k + φ k) = 0`, and `φ` is `1`-Lipschitz on that base;
* `isPreconnected_lyapunovSchmidt_graph`: the graph `{k + φ k}` is preconnected;
* `mem_lyapunovSchmidt_graph_of_zero`: every zero of `f` in a smaller ball lies on the graph.

Consequently the set of zeros near the preglued strip is connected, which is what the
topological coverage argument (`CoverageTopology.lean`) needs; no gauge fixing of the gluing
length or of the translation is required. Abstract Banach-space statements.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.Gluing

set_option autoImplicit false

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Newton–Picard in the slice with a Lipschitz remainder.** If `D Q = 1`, `‖Q‖ ≤ B`, the
remainder `g - D` is `L`-Lipschitz on the closed ball of radius `r` with `B L ≤ 1/2`, and
`B ‖g 0‖ ≤ r / 2`, then `g` has exactly one zero in `range Q ∩ closedBall 0 r`. -/
theorem exists_unique_zero_in_slice_of_lipschitz [CompleteSpace E]
    (g : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E) {B L r : ℝ}
    (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F) (hQ : ‖Q‖ ≤ B)
    (hLip : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖(g x - D x) - (g y - D y)‖ ≤ L * ‖x - y‖)
    (hBL : B * L ≤ 1 / 2) (hdefect : B * ‖g 0‖ ≤ r / 2) :
    ∃ x ∈ closedBall (0 : E) r, x ∈ Q.range ∧ g x = 0 ∧
      ∀ y ∈ closedBall (0 : E) r, y ∈ Q.range → g y = 0 → y = x := by
  set T : E → E := fun x ↦ -Q (g x - D x) with hT
  have hzero : (0 : E) ∈ closedBall (0 : E) r := by simpa using hr
  have hQle : ∀ y, ‖Q y‖ ≤ B * ‖y‖ := fun y ↦ Q.le_of_opNorm_le hQ y
  have hTlip : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖T x - T y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    have hsub : T x - T y = -Q ((g x - D x) - (g y - D y)) := by
      simp only [hT, map_sub]
      abel
    rw [hsub, norm_neg]
    calc ‖Q ((g x - D x) - (g y - D y))‖ ≤ B * ‖(g x - D x) - (g y - D y)‖ := hQle _
      _ ≤ B * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (hLip x hx y hy) hB
      _ = (B * L) * ‖x - y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hBL (norm_nonneg _)
  have hT0 : ‖T 0‖ ≤ B * ‖g 0‖ := by
    simp only [hT, map_zero, sub_zero, norm_neg]
    exact hQle _
  have hmaps : MapsTo T (closedBall (0 : E) r) (closedBall (0 : E) r) := by
    intro x hx
    have hx' : ‖x‖ ≤ r := by simpa using hx
    have h1 := hTlip x hx 0 hzero
    rw [sub_zero] at h1
    have h2 : ‖T x‖ ≤ ‖T x - T 0‖ + ‖T 0‖ := norm_le_norm_sub_add _ _
    simp only [mem_closedBall, dist_zero_right]
    linarith
  let T' : closedBall (0 : E) r → closedBall (0 : E) r := fun x ↦ ⟨T x, hmaps x.2⟩
  have hT' : ContractingWith (1 / 2) T' := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have h := hTlip x.1 x.2 y.1 y.2
    simp only [Subtype.dist_eq, dist_eq_norm, T']
    exact_mod_cast h
  let : Nonempty (closedBall (0 : E) r) := ⟨⟨0, hzero⟩⟩
  let : CompleteSpace (closedBall (0 : E) r) := isClosed_closedBall.completeSpace_coe
  let x := ContractingWith.fixedPoint T' hT'
  have hfix : T (x : E) = (x : E) := congrArg Subtype.val hT'.fixedPoint_isFixedPt
  have hDQy : ∀ y, D (Q y) = y := fun y ↦ DFunLike.congr_fun hDQ y
  have hgx : g (x : E) = 0 := by
    have h := congrArg D hfix
    simp only [hT, map_neg, hDQy] at h
    rw [neg_sub] at h
    exact sub_eq_self.1 h
  refine ⟨x, x.2, ⟨-(g (x : E) - D (x : E)), ?_⟩, hgx, ?_⟩
  · rw [map_neg]
    exact hfix
  · intro y hy hyQ hgy
    have hproj : Q (D y) = y := by
      obtain ⟨η, rfl⟩ := hyQ
      exact congrArg Q (hDQy η)
    have hyfix : T y = y := by
      simp only [hT, hgy, zero_sub, map_neg, neg_neg, hproj]
    exact congrArg Subtype.val (hT'.fixedPoint_unique (x := ⟨y, hy⟩) (Subtype.ext hyfix))

/-- The base of the Lyapunov–Schmidt reduction: kernel vectors of norm at most `κ`. -/
def lsBase (D : E →L[ℝ] F) (κ : ℝ) : Set E := {k | D k = 0 ∧ ‖k‖ ≤ κ}

theorem lsBase_eq (D : E →L[ℝ] F) (κ : ℝ) :
    lsBase D κ = (LinearMap.ker D.toLinearMap : Set E) ∩ closedBall (0 : E) κ := by
  ext k
  simp [lsBase]

theorem convex_lsBase (D : E →L[ℝ] F) (κ : ℝ) : Convex ℝ (lsBase D κ) := by
  rw [lsBase_eq]
  exact (LinearMap.ker D.toLinearMap).convex.inter (convex_closedBall _ _)

/-- **Lyapunov–Schmidt reduction at a fixed parameter.** With `D Q = 1`, `‖Q‖ ≤ B`, an
`L`-Lipschitz remainder `f - D` on the ball of radius `ρ`, `B L ≤ 1/2`, `κ + r ≤ ρ` and
`B (‖f 0‖ + L κ) ≤ r / 2`: for every `k ∈ ker D` with `‖k‖ ≤ κ` there is exactly one
`φ k ∈ range Q`, `‖φ k‖ ≤ r`, with `f (k + φ k) = 0`, and `φ` is `1`-Lipschitz there. -/
theorem exists_lyapunovSchmidt [CompleteSpace E]
    (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E) {B L ρ κ r : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F) (hQ : ‖Q‖ ≤ B)
    (hLip : ∀ x ∈ closedBall (0 : E) ρ, ∀ y ∈ closedBall (0 : E) ρ,
      ‖(f x - D x) - (f y - D y)‖ ≤ L * ‖x - y‖)
    (hBL : B * L ≤ 1 / 2) (hκr : κ + r ≤ ρ) (hdefect : B * (‖f 0‖ + L * κ) ≤ r / 2) :
    ∃ φ : E → E, LipschitzOnWith 1 φ (lsBase D κ) ∧ ∀ k ∈ lsBase D κ,
      φ k ∈ closedBall (0 : E) r ∧ φ k ∈ Q.range ∧ f (k + φ k) = 0 ∧
      ∀ x ∈ closedBall (0 : E) r, x ∈ Q.range → f (k + x) = 0 → x = φ k := by
  have hball : ∀ k ∈ lsBase D κ, ∀ x ∈ closedBall (0 : E) r, k + x ∈ closedBall (0 : E) ρ := by
    intro k hk x hx
    have hx' : ‖x‖ ≤ r := by simpa using hx
    simp only [mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (by linarith [hk.2])
  have hshift : ∀ k ∈ lsBase D κ, ∀ x, f (k + x) - D x = f (k + x) - D (k + x) := by
    intro k hk x
    rw [map_add, hk.1, zero_add]
  have hsolve : ∀ k ∈ lsBase D κ, ∃ x ∈ closedBall (0 : E) r, x ∈ Q.range ∧ f (k + x) = 0 ∧
      ∀ y ∈ closedBall (0 : E) r, y ∈ Q.range → f (k + y) = 0 → y = x := by
    intro k hk
    have hzero : (0 : E) ∈ closedBall (0 : E) ρ := by
      have : 0 ≤ ρ := by linarith [(norm_nonneg k).trans hk.2]
      simpa using this
    have hk0 : k ∈ closedBall (0 : E) ρ := by simpa using hball k hk 0 (by simpa using hr)
    have hfk : ‖f k‖ ≤ ‖f 0‖ + L * κ := by
      have h := hLip k hk0 0 hzero
      rw [hk.1, map_zero, sub_zero, sub_zero, sub_zero] at h
      have h2 : ‖f k‖ ≤ ‖f k - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
      have h3 : L * ‖k‖ ≤ L * κ := mul_le_mul_of_nonneg_left hk.2 hL
      linarith
    refine exists_unique_zero_in_slice_of_lipschitz (fun x ↦ f (k + x)) D Q hB hr hDQ hQ
      (fun x hx y hy ↦ ?_) hBL ?_
    · rw [hshift k hk x, hshift k hk y]
      refine (hLip _ (hball k hk x hx) _ (hball k hk y hy)).trans_eq ?_
      congr 1
      rw [add_sub_add_left_eq_sub]
    · simp only [add_zero]
      exact (mul_le_mul_of_nonneg_left hfk hB).trans hdefect
  choose! φ hφball hφQ hφzero hφuniq using hsolve
  refine ⟨φ, ?_, fun k hk ↦ ⟨hφball k hk, hφQ k hk, hφzero k hk, hφuniq k hk⟩⟩
  have hDQy : ∀ y, D (Q y) = y := fun y ↦ DFunLike.congr_fun hDQ y
  -- Each `φ k` is the fixed point `-Q (f (k + φ k) - D (k + φ k))`.
  have hfixed : ∀ k ∈ lsBase D κ, φ k = -Q (f (k + φ k) - D (k + φ k)) := by
    intro k hk
    obtain ⟨η, hη⟩ := hφQ k hk
    rw [hφzero k hk, zero_sub, map_neg, neg_neg, map_add, hk.1, zero_add, ← hη]
    exact (congrArg Q (hDQy η)).symm
  refine LipschitzOnWith.of_dist_le_mul fun k hk k' hk' ↦ ?_
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  have hk0 := hball k hk (φ k) (hφball k hk)
  have hk0' := hball k' hk' (φ k') (hφball k' hk')
  have hdiff : φ k - φ k' = -Q ((f (k + φ k) - D (k + φ k)) - (f (k' + φ k') - D (k' + φ k'))) := by
    calc φ k - φ k' = -Q (f (k + φ k) - D (k + φ k)) - -Q (f (k' + φ k') - D (k' + φ k')) := by
          rw [← hfixed k hk, ← hfixed k' hk']
      _ = _ := by simp only [map_sub]; abel
  have hest : ‖φ k - φ k'‖ ≤ (1 / 2 : ℝ) * (‖k - k'‖ + ‖φ k - φ k'‖) := by
    calc ‖φ k - φ k'‖
        = ‖Q ((f (k + φ k) - D (k + φ k)) - (f (k' + φ k') - D (k' + φ k')))‖ := by
          rw [hdiff, norm_neg]
      _ ≤ B * ‖(f (k + φ k) - D (k + φ k)) - (f (k' + φ k') - D (k' + φ k'))‖ :=
          Q.le_of_opNorm_le hQ _
      _ ≤ B * (L * ‖(k + φ k) - (k' + φ k')‖) :=
          mul_le_mul_of_nonneg_left (hLip _ hk0 _ hk0') hB
      _ ≤ B * (L * (‖k - k'‖ + ‖φ k - φ k'‖)) := by
          have h : ‖(k + φ k) - (k' + φ k')‖ ≤ ‖k - k'‖ + ‖φ k - φ k'‖ := by
            rw [add_sub_add_comm]
            exact norm_add_le _ _
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hL) hB
      _ = (B * L) * (‖k - k'‖ + ‖φ k - φ k'‖) := by ring
      _ ≤ (1 / 2 : ℝ) * (‖k - k'‖ + ‖φ k - φ k'‖) :=
          mul_le_mul_of_nonneg_right hBL (by positivity)
  linarith

/-- The Lyapunov–Schmidt graph over a convex base is preconnected. -/
theorem isPreconnected_lyapunovSchmidt_graph (D : E →L[ℝ] F) (κ : ℝ) {φ : E → E}
    (hφ : LipschitzOnWith 1 φ (lsBase D κ)) :
    IsPreconnected ((fun k ↦ k + φ k) '' lsBase D κ) :=
  (convex_lsBase D κ).isPreconnected.image _ (continuousOn_id.add hφ.continuousOn)

/-- Every zero of `f` in a ball of radius `ρ₀` with `(1 + B ‖D‖) ρ₀ ≤ κ` and `B ‖D‖ ρ₀ ≤ r`
lies on the Lyapunov–Schmidt graph: it is `k + φ k` with `k = z - Q D z`. -/
theorem mem_lyapunovSchmidt_graph_of_zero (f : E → F) (D : E →L[ℝ] F) (Q : F →L[ℝ] E)
    {B κ r ρ₀ : ℝ} (hDQ : D.comp Q = ContinuousLinearMap.id ℝ F) (hQ : ‖Q‖ ≤ B)
    {φ : E → E} (huniq : ∀ k ∈ lsBase D κ, ∀ x ∈ closedBall (0 : E) r, x ∈ Q.range →
      f (k + x) = 0 → x = φ k)
    (hκ : (1 + B * ‖D‖) * ρ₀ ≤ κ) (hr : B * ‖D‖ * ρ₀ ≤ r)
    {z : E} (hz : z ∈ closedBall (0 : E) ρ₀) (hfz : f z = 0) :
    z ∈ (fun k ↦ k + φ k) '' lsBase D κ := by
  have hz' : ‖z‖ ≤ ρ₀ := by simpa using hz
  have hDQy : ∀ y, D (Q y) = y := fun y ↦ DFunLike.congr_fun hDQ y
  have hB : 0 ≤ B := (norm_nonneg _).trans hQ
  have hQD : ‖Q (D z)‖ ≤ B * ‖D‖ * ρ₀ := by
    calc ‖Q (D z)‖ ≤ B * ‖D z‖ := Q.le_of_opNorm_le hQ _
      _ ≤ B * (‖D‖ * ‖z‖) := mul_le_mul_of_nonneg_left (D.le_opNorm z) hB
      _ ≤ B * (‖D‖ * ρ₀) := by gcongr
      _ = B * ‖D‖ * ρ₀ := by ring
  have hk : z - Q (D z) ∈ lsBase D κ := by
    refine ⟨by rw [map_sub, hDQy, sub_self], ?_⟩
    calc ‖z - Q (D z)‖ ≤ ‖z‖ + ‖Q (D z)‖ := norm_sub_le _ _
      _ ≤ ρ₀ + B * ‖D‖ * ρ₀ := add_le_add hz' hQD
      _ = (1 + B * ‖D‖) * ρ₀ := by ring
      _ ≤ κ := hκ
  have hx : Q (D z) ∈ closedBall (0 : E) r := by
    simp only [mem_closedBall, dist_zero_right]
    exact hQD.trans hr
  have h := huniq _ hk (Q (D z)) hx ⟨D z, rfl⟩ (by rw [sub_add_cancel]; exact hfz)
  refine ⟨z - Q (D z), hk, ?_⟩
  change z - Q (D z) + φ (z - Q (D z)) = z
  rw [← h, sub_add_cancel]

end JainFirst.Unconditional.Gluing

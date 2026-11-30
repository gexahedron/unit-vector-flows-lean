module

public import JainFirst.Native.StripAnalysis.StripTailModel
public import JainFirst.Native.StripAnalysis.CRCoefficient

/-!
# A smooth path of genuine complex structures to a constant one (Lemma 2 of C3, algebra)

For complex structures `A, J` (`A² = J² = -1`) the conjugating frame
`g_β = (1 - β) A + (1 + β) J` intertwines: `g_0 J = A g_0` and `g_1 = 2J`. Hence
`complexPath A J β = g_β J g_β⁻¹` is a GENUINE complex structure for every `β` with `g_β`
invertible (`complexPath_mul_self`), equals `A` at `β = 0` and `J` at `β = 1`, depends smoothly on
`(A, β)`, and `complexPath A J β - A = -2β (A - J) J g_β⁻¹` (`complexPath_sub`), so
`‖complexPath A J β - A‖ ≤ 2 ‖J‖² ‖A - J‖` once `‖J‖ ‖A - J‖ ≤ 1` and `β ∈ [0,1]`.

On jet symbols `M (a, b, c) = b + P c + Z a` (`jetPrincipal M = P`, `jetZeroth M = Z`),
`replaceJet M J β = ∂s + complexPath P J β ∂t + (1 - β) Z` is the replaced symbol of the deep
replacement: it equals `M` at `β = 0`, the constant symbol `stripTailConstantSymbol J` at `β = 1`,
and `‖replaceJet M J β - M‖ ≤ (2 ‖J‖² + 1) ‖M - stripTailConstantSymbol J‖`.
-/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Capping

open JainFirst.Native.StripAnalysis

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Endo" => (V →L[ℝ] V)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)

/-- The conjugating frame `(1 - β) A + (1 + β) J`. -/
@[expose] def complexPathFrame (A J : Endo) (β : ℝ) : Endo := (1 - β) • A + (1 + β) • J

/-- The complex structure `g_β J g_β⁻¹` on the path from `A` (`β = 0`) to `J` (`β = 1`). -/
@[expose] def complexPath (A J : Endo) (β : ℝ) : Endo :=
  complexPathFrame A J β * J * Ring.inverse (complexPathFrame A J β)

/-- **Genuine complex structures along the path.** -/
theorem complexPath_mul_self {A J : Endo} {β : ℝ} (hJ : J * J = -1)
    (hg : IsUnit (complexPathFrame A J β)) :
    complexPath A J β * complexPath A J β = -1 := by
  obtain ⟨u, hu⟩ := hg
  unfold complexPath
  rw [← hu, Ring.inverse_unit]
  calc (↑u * J * ↑u⁻¹) * (↑u * J * ↑u⁻¹) = ↑u * (J * J) * ↑u⁻¹ := by
        simp only [mul_assoc, Units.inv_mul_cancel_left]
    _ = -1 := by rw [hJ]; simp

theorem complexPath_zero {A J : Endo} (hA : A * A = -1) (hJ : J * J = -1)
    (hg : IsUnit (complexPathFrame A J 0)) : complexPath A J 0 = A := by
  have hcomm : complexPathFrame A J 0 * J = A * complexPathFrame A J 0 := by
    simp only [complexPathFrame, sub_zero, add_zero, one_smul, add_mul, mul_add, hA, hJ]
    abel
  unfold complexPath
  rw [hcomm, mul_assoc, Ring.mul_inverse_cancel _ hg, mul_one]

theorem complexPath_one {A J : Endo} (hJ : J * J = -1) : complexPath A J 1 = J := by
  have hg : complexPathFrame A J 1 = (2 : ℝ) • J := by
    simp only [complexPathFrame, sub_self, zero_smul, zero_add]
    norm_num
  have hu : IsUnit ((2 : ℝ) • J) := by
    refine ⟨⟨(2 : ℝ) • J, (-(1 / 2 : ℝ)) • J, ?_, ?_⟩, rfl⟩ <;>
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hJ]
      norm_num
  unfold complexPath
  have hc : (2 : ℝ) • J * J = J * ((2 : ℝ) • J) := by rw [smul_mul_assoc, mul_smul_comm]
  rw [hg, hc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

/-- The explicit difference from the starting structure. -/
theorem complexPath_sub {A J : Endo} {β : ℝ} (hA : A * A = -1) (hJ : J * J = -1)
    (hg : IsUnit (complexPathFrame A J β)) :
    complexPath A J β - A =
      (-(2 * β)) • ((A - J) * J * Ring.inverse (complexPathFrame A J β)) := by
  have key : complexPathFrame A J β * J - A * complexPathFrame A J β =
      (-(2 * β)) • ((A - J) * J) := by
    simp only [complexPathFrame, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, hA, hJ]
    module
  calc complexPath A J β - A = (complexPathFrame A J β * J - A * complexPathFrame A J β) *
        Ring.inverse (complexPathFrame A J β) := by
        rw [sub_mul, mul_assoc A, Ring.mul_inverse_cancel _ hg, mul_one]
        rfl
    _ = _ := by rw [key, smul_mul_assoc]

variable [CompleteSpace V]

/-- **Invertibility of the frame with an explicit inverse bound** near `J`. -/
theorem isUnit_complexPathFrame_and_norm_inverse_le {A J : Endo} {β : ℝ} (hJ : J * J = -1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hAJ : ‖J‖ * ‖A - J‖ ≤ 1) :
    IsUnit (complexPathFrame A J β) ∧ ‖Ring.inverse (complexPathFrame A J β)‖ ≤ ‖J‖ := by
  set x : Endo := ((1 - β) / 2) • (J * (A - J)) with hxdef
  have hx : ‖x‖ ≤ 1 / 2 := by
    rw [hxdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc (1 - β) / 2 * ‖J * (A - J)‖ ≤ 1 / 2 * (‖J‖ * ‖A - J‖) :=
          mul_le_mul (by linarith) (norm_mul_le _ _) (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 2 := by nlinarith
  have hx1 : ‖x‖ < 1 := by linarith
  let U2 : Endoˣ := ⟨(2 : ℝ) • J, (-(1 / 2 : ℝ)) • J, by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hJ]; norm_num, by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hJ]; norm_num⟩
  let u : Endoˣ := U2 * Units.oneSub x hx1
  have hfac : complexPathFrame A J β = (u : Endo) := by
    have h1 : ((2 : ℝ) • J) * x = (1 - β) • (J * J * (A - J)) := by
      rw [hxdef, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      congr 1
      ring
    have hu : (u : Endo) = ((2 : ℝ) • J) * (1 - x) := rfl
    rw [hu, mul_sub, mul_one, h1, hJ]
    simp only [complexPathFrame, neg_mul, one_mul, smul_neg, sub_neg_eq_add, smul_sub]
    module
  refine ⟨hfac ▸ u.isUnit, ?_⟩
  rw [hfac, Ring.inverse_unit]
  have hinv : ((u⁻¹ : Endoˣ) : Endo) = (∑' n : ℕ, x ^ n) * (-(1 / 2 : ℝ)) • J := rfl
  rw [hinv]
  have hsum : ‖∑' n : ℕ, x ^ n‖ ≤ 2 := by
    have h := tsum_geometric_le_of_norm_lt_one x hx1
    have h1 : ‖(1 : Endo)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h2 : (1 - ‖x‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  calc ‖(∑' n : ℕ, x ^ n) * (-(1 / 2 : ℝ)) • J‖
      ≤ ‖∑' n : ℕ, x ^ n‖ * ‖(-(1 / 2 : ℝ)) • J‖ := norm_mul_le _ _
    _ ≤ 2 * (1 / 2 * ‖J‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        norm_num
        exact mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = ‖J‖ := by ring

/-- **Lipschitz bound of the path** near `J`. -/
theorem norm_complexPath_sub_le {A J : Endo} {β : ℝ} (hA : A * A = -1) (hJ : J * J = -1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hAJ : ‖J‖ * ‖A - J‖ ≤ 1) :
    ‖complexPath A J β - A‖ ≤ 2 * ‖J‖ ^ 2 * ‖A - J‖ := by
  obtain ⟨hu, hinv⟩ := isUnit_complexPathFrame_and_norm_inverse_le hJ hβ0 hβ1 hAJ
  rw [complexPath_sub hA hJ hu, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by linarith)]
  calc 2 * β * ‖(A - J) * J * Ring.inverse (complexPathFrame A J β)‖
      ≤ 2 * 1 * (‖A - J‖ * ‖J‖ * ‖J‖) := by
        apply mul_le_mul (by linarith) _ (norm_nonneg _) (by norm_num)
        exact (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hinv (norm_nonneg _)
          (by positivity))
    _ = 2 * ‖J‖ ^ 2 * ‖A - J‖ := by ring

omit [CompleteSpace V] in
/-- **Smoothness of the path** in the structure and the parameter. -/
theorem contDiffOn_complexPath [CompleteSpace V] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X → Endo} {β : X → ℝ} {J : Endo} {s : Set X} (hA : ContDiffOn ℝ ∞ A s)
    (hβ : ContDiffOn ℝ ∞ β s) (hu : ∀ q ∈ s, IsUnit (complexPathFrame (A q) J (β q))) :
    ContDiffOn ℝ ∞ (fun q ↦ complexPath (A q) J (β q)) s := by
  have hg : ContDiffOn ℝ ∞ (fun q ↦ complexPathFrame (A q) J (β q)) s :=
    ((contDiffOn_const.sub hβ).smul hA).add ((contDiffOn_const.add hβ).smul contDiffOn_const)
  have hi : ContDiffOn ℝ ∞ (fun q ↦ Ring.inverse (complexPathFrame (A q) J (β q))) s := by
    intro q hq
    obtain ⟨v, hv⟩ := hu q hq
    have h := contDiffAt_ringInverse ℝ (n := ∞) v
    rw [hv] at h
    exact h.comp_contDiffWithinAt q (hg q hq)
  exact (hg.mul contDiffOn_const).mul hi

/-! ### Jet symbols -/

omit [CompleteSpace V]

/-- The `∂t` coefficient of a jet symbol. -/
@[expose] def jetPrincipal (M : Symbol) : Endo :=
  M.comp ((ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V))

/-- The zeroth-order coefficient of a jet symbol. -/
@[expose] def jetZeroth (M : Symbol) : Endo := M.comp (ContinuousLinearMap.inl ℝ V (V × V))

theorem jetPrincipal_apply (M : Symbol) (c : V) : jetPrincipal M c = M (0, 0, c) := rfl

theorem jetZeroth_apply (M : Symbol) (a : V) : jetZeroth M a = M (a, 0, 0) := rfl

/-- A symbol with identity `∂s` coefficient is the Cauchy–Riemann symbol of its coefficients. -/
theorem eq_stripCRJetCoefficient (M : Symbol) (h : ∀ b, M (0, b, 0) = b) :
    M = stripCRJetCoefficient (jetPrincipal M) (jetZeroth M) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨a, b, c⟩ := v
  have hsplit : ((a, b, c) : V × V × V) = (0, b, 0) + ((0, 0, c) + (a, 0, 0)) := by simp
  rw [stripCRJetCoefficient_apply, jetPrincipal_apply, jetZeroth_apply, hsplit, map_add, map_add,
    h b, add_assoc]
  simp

theorem jetPrincipal_stripCRJetCoefficient (P Z : Endo) :
    jetPrincipal (stripCRJetCoefficient P Z) = P := by
  ext1 c
  simp [jetPrincipal_apply, stripCRJetCoefficient_apply]

theorem stripCRJetCoefficient_ds (P Z : Endo) (b : V) :
    stripCRJetCoefficient P Z (0, b, 0) = b := by
  simp [stripCRJetCoefficient_apply]

theorem stripCRJetCoefficient_zero (J : Endo) :
    stripCRJetCoefficient J 0 = stripTailConstantSymbol J := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [stripCRJetCoefficient_apply, stripTailConstantSymbol_apply]
  simp

theorem norm_stripCRJetCoefficient_sub_le (P P' Z Z' : Endo) :
    ‖stripCRJetCoefficient P Z - stripCRJetCoefficient P' Z'‖ ≤ ‖P - P'‖ + ‖Z - Z'‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : (stripCRJetCoefficient P Z - stripCRJetCoefficient P' Z') v =
      (P - P') v.2.2 + (Z - Z') v.1 := by
    simp only [sub_apply, stripCRJetCoefficient_apply]
    abel
  rw [he]
  calc _ ≤ ‖(P - P') v.2.2‖ + ‖(Z - Z') v.1‖ := norm_add_le _ _
    _ ≤ ‖P - P'‖ * ‖v‖ + ‖Z - Z'‖ * ‖v‖ := add_le_add
        (((P - P').le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((norm_snd_le v.2).trans (norm_snd_le v)) (norm_nonneg _)))
        (((Z - Z').le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)))
    _ = (‖P - P'‖ + ‖Z - Z'‖) * ‖v‖ := (add_mul _ _ _).symm

theorem norm_jetPrincipal_sub_le (M : Symbol) (J : Endo) :
    ‖jetPrincipal M - J‖ ≤ ‖M - stripTailConstantSymbol J‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro c
  have he : (jetPrincipal M - J) c = (M - stripTailConstantSymbol J) (0, 0, c) := by
    simp [jetPrincipal_apply, stripTailConstantSymbol_apply]
  rw [he]
  refine ((M - stripTailConstantSymbol J).le_opNorm _).trans (le_of_eq ?_)
  congr 1
  simp [Prod.norm_def]

theorem norm_jetZeroth_le (M : Symbol) (J : Endo) :
    ‖jetZeroth M‖ ≤ ‖M - stripTailConstantSymbol J‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  have he : jetZeroth M a = (M - stripTailConstantSymbol J) (a, 0, 0) := by
    simp [jetZeroth_apply, stripTailConstantSymbol_apply]
  rw [he]
  refine ((M - stripTailConstantSymbol J).le_opNorm _).trans (le_of_eq ?_)
  congr 1
  simp [Prod.norm_def]

/-- **The replaced symbol** `∂s + complexPath P J β ∂t + (1 - β) Z`. -/
@[expose] def replaceJet (M : Symbol) (J : Endo) (β : ℝ) : Symbol :=
  stripCRJetCoefficient (complexPath (jetPrincipal M) J β) ((1 - β) • jetZeroth M)

theorem replaceJet_ds (M : Symbol) (J : Endo) (β : ℝ) (b : V) : replaceJet M J β (0, b, 0) = b :=
  stripCRJetCoefficient_ds _ _ b

theorem jetPrincipal_replaceJet (M : Symbol) (J : Endo) (β : ℝ) :
    jetPrincipal (replaceJet M J β) = complexPath (jetPrincipal M) J β :=
  jetPrincipal_stripCRJetCoefficient _ _

theorem replaceJet_zero {M : Symbol} {J : Endo} (hds : ∀ b, M (0, b, 0) = b)
    (hM : jetPrincipal M * jetPrincipal M = -1) (hJ : J * J = -1)
    (hg : IsUnit (complexPathFrame (jetPrincipal M) J 0)) : replaceJet M J 0 = M := by
  unfold replaceJet
  rw [complexPath_zero hM hJ hg, sub_zero, one_smul, ← eq_stripCRJetCoefficient M hds]

theorem replaceJet_one (M : Symbol) {J : Endo} (hJ : J * J = -1) :
    replaceJet M J 1 = stripTailConstantSymbol J := by
  unfold replaceJet
  rw [complexPath_one hJ, sub_self, zero_smul, stripCRJetCoefficient_zero]

variable [CompleteSpace V]

/-- **Smallness of the replacement**: the replaced symbol differs from `M` by at most
`(2 ‖J‖² + 1) ‖M - (∂s + J ∂t)‖`. -/
theorem norm_replaceJet_sub_le {M : Symbol} {J : Endo} {β : ℝ} (hds : ∀ b, M (0, b, 0) = b)
    (hM : jetPrincipal M * jetPrincipal M = -1) (hJ : J * J = -1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hsmall : ‖J‖ * ‖M - stripTailConstantSymbol J‖ ≤ 1) :
    ‖replaceJet M J β - M‖ ≤ (2 * ‖J‖ ^ 2 + 1) * ‖M - stripTailConstantSymbol J‖ := by
  have hP := norm_jetPrincipal_sub_le M J
  have hZ := norm_jetZeroth_le M J
  have hAJ : ‖J‖ * ‖jetPrincipal M - J‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans hsmall
  have h1 := norm_complexPath_sub_le hM hJ hβ0 hβ1 hAJ
  have hdiff : replaceJet M J β - M = stripCRJetCoefficient (complexPath (jetPrincipal M) J β)
      ((1 - β) • jetZeroth M) - stripCRJetCoefficient (jetPrincipal M) (jetZeroth M) := by
    rw [← eq_stripCRJetCoefficient M hds]
    rfl
  rw [hdiff]
  refine (norm_stripCRJetCoefficient_sub_le _ _ _ _).trans ?_
  have h2 : ‖(1 - β) • jetZeroth M - jetZeroth M‖ ≤ ‖M - stripTailConstantSymbol J‖ := by
    have he : (1 - β) • jetZeroth M - jetZeroth M = (-β) • jetZeroth M := by module
    rw [he, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hβ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hβ1).trans hZ
  have h3 : 2 * ‖J‖ ^ 2 * ‖jetPrincipal M - J‖ ≤ 2 * ‖J‖ ^ 2 * ‖M - stripTailConstantSymbol J‖ :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  linarith

/-- Near the constant symbol the replacement frame is invertible for all `β ∈ [0, 1]`. -/
theorem isUnit_replaceJet_frame {M : Symbol} {J : Endo} {β : ℝ} (hJ : J * J = -1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hsmall : ‖J‖ * ‖M - stripTailConstantSymbol J‖ ≤ 1) :
    IsUnit (complexPathFrame (jetPrincipal M) J β) :=
  (isUnit_complexPathFrame_and_norm_inverse_le hJ hβ0 hβ1
    ((mul_le_mul_of_nonneg_left (norm_jetPrincipal_sub_le M J) (norm_nonneg _)).trans hsmall)).1

/-- The replaced symbol has a genuine complex structure as `∂t` coefficient. -/
theorem jetPrincipal_replaceJet_mul_self {M : Symbol} {J : Endo} {β : ℝ} (hJ : J * J = -1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hsmall : ‖J‖ * ‖M - stripTailConstantSymbol J‖ ≤ 1) :
    jetPrincipal (replaceJet M J β) * jetPrincipal (replaceJet M J β) = -1 := by
  rw [jetPrincipal_replaceJet]
  exact complexPath_mul_self hJ (isUnit_replaceJet_frame hJ hβ0 hβ1 hsmall)

/-- Smoothness of the replaced symbol field. -/
theorem contDiffOn_replaceJet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : X → Symbol} {β : X → ℝ} {J : Endo} {s : Set X} (hM : ContDiffOn ℝ ∞ M s)
    (hβ : ContDiffOn ℝ ∞ β s)
    (hu : ∀ q ∈ s, IsUnit (complexPathFrame (jetPrincipal (M q)) J (β q))) :
    ContDiffOn ℝ ∞ (fun q ↦ replaceJet (M q) J (β q)) s := by
  have hP : ContDiffOn ℝ ∞ (fun q ↦ jetPrincipal (M q)) s :=
    hM.clm_comp contDiffOn_const
  have hZ : ContDiffOn ℝ ∞ (fun q ↦ jetZeroth (M q)) s := hM.clm_comp contDiffOn_const
  have hpath := contDiffOn_complexPath hP hβ hu
  have hZ' : ContDiffOn ℝ ∞ (fun q ↦ (1 - β q) • jetZeroth (M q)) s :=
    (contDiffOn_const.sub hβ).smul hZ
  have hform : (fun q ↦ replaceJet (M q) J (β q)) = fun q ↦
      ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
        (complexPath (jetPrincipal (M q)) J (β q)).comp
          ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
        ((1 - β q) • jetZeroth (M q)).comp (ContinuousLinearMap.fst ℝ V (V × V)) := by
    funext q
    rfl
  rw [hform]
  exact (contDiffOn_const.add (hpath.clm_comp contDiffOn_const)).add (hZ'.clm_comp contDiffOn_const)

end JainFirst.Unconditional.Polygon.Capping

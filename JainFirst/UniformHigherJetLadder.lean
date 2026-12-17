/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import JainFirst.UniformEllipticInterior
import all JainFirst.UniformEllipticInterior
import all JainFirst.CompactnessG3bElliptic
import TauCeti.Analysis.Sobolev.Local.SobolevEmbedding
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Topology.Sets.Opens

/-!
# The uniform first-order estimate without loss of solution exponent

The Sobolev exponent ladder upgrades the existing order-zero estimate to an
estimate in the same exponent as the solution. Constants are uniform over bounded
Sobolev coefficient sets. These proofs backport the remaining estimate ladder from
Tau Ceti's newer `RoughCoefficients/Estimate` module to Lean 4.36.
-/

public noncomputable section

open MeasureTheory TopologicalSpace Complex Set
open scoped ENNReal NNReal

namespace TauCeti

/-- Restriction of Sobolev Cauchy–Riemann coefficients to a smaller open set. -/
theorem IsSobolevCRCoefficients.mono {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞} {Ω W : Opens ℂ}
    {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}
    (h : IsSobolevCRCoefficients p Ω J DJ S) (hW : W ≤ Ω) :
    IsSobolevCRCoefficients p W J DJ S :=
  ⟨h.hasWeakFDerivOn.mono hW, h.memLpLoc_coeff.mono_set hW,
    h.memLpLoc_deriv.mono_set hW, h.memLpLoc_zeroth.mono_set hW⟩

/-- A weak solution may be read with any other locally valid solution exponent. -/
theorem IsWeakCRSolution.of_memLpLoc {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {p q : ℝ≥0∞} {Ω : Opens ℂ}
    {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {ξ η : ℂ → V}
    (h : IsWeakCRSolution q Ω J DJ S ξ η) (hξ : MemLpLoc p Ω ξ) :
    IsWeakCRSolution p Ω J DJ S ξ η :=
  isWeakCRSolution_iff.2 ⟨hξ, (isWeakCRSolution_iff.1 h).2⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω : Opens ℂ} {p q r : ℝ≥0∞}

/-- The bookkeeping of one rung of the estimate ladder:
`x (a + y (z a + b)) ≤ x (1 + y z + y) (a + b)`. -/
private theorem mul_add_mul_le_mul_mul_add (x y z a b : ℝ≥0∞) :
    x * (a + y * (z * a + b)) ≤ x * (1 + y * z + y) * (a + b) :=
  calc x * (a + y * (z * a + b)) ≤ x * (a + y * (z * a + b) + (b + y * z * b + y * a)) :=
        mul_le_mul_right le_self_add _
    _ = x * (1 + y * z + y) * (a + b) := by ring

variable (V) in
/-- The interior `W^{1,r}(U)` estimate for weak solutions in `Lˢ_loc(Ω)`, with a constant
uniform over coefficients bounded by `M`. -/
private def HasCREstimate (p r s : ℝ≥0∞) (M : ℝ≥0) (Ω : Opens ℂ) (U : Set ℂ) : Prop :=
  ∃ C : ℝ≥0, ∀ (J S : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (ξ η : ℂ → V),
    IsWeakCRSolution s Ω J DJ S ξ η → IsSobolevCRCoefficients p Ω J DJ S →
    (∀ᵐ z ∂volume.restrict Ω, J z * J z = -1) → eLpNormWkp p Ω 1 J ≤ M →
    eLpNorm S p (volume.restrict Ω) ≤ M → MemLpLoc r Ω η →
    eLpNormWkp r U 1 ξ ≤ C * (eLpNorm η r (volume.restrict Ω) + eLpNorm ξ s (volume.restrict Ω))

/-- One rung of the estimate ladder. Let `1/r' = 1/p + 1/s` with `1 < r' ≤ r < ∞`, and let `s'`
be an exponent with `W^{1,r'}_loc ⊂ L^{s'}_loc` and the local Sobolev estimate. If the estimate
holds for solutions in `L^{s'}_loc` on every open set, it holds for solutions in `Lˢ_loc`: the
order-zero estimate bounds `ξ` in `W^{1,r'}`, and the Sobolev estimate bounds it in `L^{s'}`, on
nested open sets `U ⋐ W₁ ⋐ W ⋐ W₀ ⋐ Ω`. -/
private theorem hasCREstimate_of_rung [FiniteDimensional ℝ V] (hp : 2 < p) (hr_top : r ≠ ⊤)
    (M : ℝ≥0) {s s' : ℝ≥0∞} (hr'1 : 1 < (p⁻¹ + s⁻¹)⁻¹) (hr'r : (p⁻¹ + s⁻¹)⁻¹ ≤ r)
    (hest : ∀ {U : Set ℂ} {W : Opens ℂ}, IsCompact (closure U) → closure U ⊆ W →
      ∃ C : ℝ≥0, ∀ u : ℂ → V,
        eLpNorm u s' (volume.restrict U) ≤ C * eLpNormWkp (p⁻¹ + s⁻¹)⁻¹ W 1 u)
    (ih : ∀ (Ω : Opens ℂ) (U : Set ℂ), IsCompact (closure U) → closure U ⊆ Ω →
      HasCREstimate V p r s' M Ω U)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    HasCREstimate V p r s M Ω U := by
  have hr'_top : (p⁻¹ + s⁻¹)⁻¹ ≠ ⊤ := ne_top_of_le_ne_top hr_top hr'r
  obtain ⟨W₁, hUW₁, hW₁Ω, hW₁c⟩ := Opens.exists_between_and_isCompact_closure hUc hUΩ
  obtain ⟨W, hW₁W, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hW₁c hW₁Ω
  obtain ⟨W₀, hWW₀, hW₀Ω, hW₀c⟩ := Opens.exists_between_and_isCompact_closure hWc hWΩ
  have hW₀le : W₀ ≤ Ω := subset_closure.trans hW₀Ω
  have hW₁W₀ : W₁ ≤ W₀ := subset_closure.trans (hW₁W.trans (subset_closure.trans hWW₀))
  obtain ⟨C₁, hC₁⟩ := ih W₁ U hUc hUW₁
  obtain ⟨CS, hCS⟩ := hest hW₁c hW₁W
  obtain ⟨C₀, hC₀⟩ := exists_eLpNormWkp_one_le_of_isWeakCRSolution (V := V) (Ω := W₀) (q := s)
    hp (by rw [inv_inv]) hr'1 hr'_top hWc hWW₀ M
  have : IsFiniteMeasure (volume.restrict (W₀ : Set ℂ)) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hW₀c.measure_lt_top).ne
  obtain ⟨c, hc⟩ := exists_eLpNorm_le_mul_eLpNorm_of_le (μ := volume.restrict (W₀ : Set ℂ))
    (E := V) hr'r
  refine ⟨C₁ * (1 + CS * C₀ * c + CS * C₀), fun J S DJ ξ η h hco hJ2 hJM hSM hη => ?_⟩
  have hμ₀ : volume.restrict (W₀ : Set ℂ) ≤ volume.restrict Ω := Measure.restrict_mono hW₀le le_rfl
  have hμ₁ : volume.restrict (W₁ : Set ℂ) ≤ volume.restrict Ω :=
    Measure.restrict_mono (hW₁W₀.trans hW₀le) le_rfl
  have hηr' : MemLpLoc (p⁻¹ + s⁻¹)⁻¹ W₀ η := (hη.mono_set hW₀le).mono_exponent hr'r
  -- The solution is in `L^{s'}_loc` on `W₀`, by the qualitative order-zero lemma.
  have hξs' : MemLpLoc s' W₀ ξ := MemWkpLoc.memLpLoc_of_forall_exists_eLpNorm_le
    ((h.mono hW₀le).memWkpLoc_one (hco.mono hW₀le) hp
    (ae_mono hμ₀ hJ2) hr'1 hr'_top (by rw [inv_inv]) hηr') hest
  have h₁ := hC₁ J S DJ ξ η ((h.mono (hW₁W₀.trans hW₀le)).of_memLpLoc (hξs'.mono_set hW₁W₀))
    (hco.mono (hW₁W₀.trans hW₀le)) (ae_mono hμ₁ hJ2)
    ((eLpNormWkp_mono_set (hW₁W₀.trans hW₀le)).trans hJM)
    ((eLpNorm_mono_measure _ hμ₁).trans hSM) (hη.mono_set (hW₁W₀.trans hW₀le))
  have h₀ := hC₀ J S DJ ξ η (h.mono hW₀le) (hco.mono hW₀le) (ae_mono hμ₀ hJ2)
    ((eLpNormWkp_mono_set hW₀le).trans hJM) ((eLpNorm_mono_measure _ hμ₀).trans hSM) hηr'
  set a := eLpNorm η r (volume.restrict Ω)
  set b := eLpNorm ξ s (volume.restrict Ω)
  calc eLpNormWkp r U 1 ξ
      ≤ C₁ * (eLpNorm η r (volume.restrict W₁) + eLpNorm ξ s' (volume.restrict W₁)) := h₁
    -- the Sobolev or Morrey estimate on `W₁ ⋐ W`
    _ ≤ C₁ * (a + CS * eLpNormWkp (p⁻¹ + s⁻¹)⁻¹ W 1 ξ) := by
      gcongr
      exacts [eLpNorm_mono_measure _ hμ₁, hCS ξ]
    -- the order-zero estimate on `W ⋐ W₀`
    _ ≤ C₁ * (a + CS * (C₀ * (eLpNorm η (p⁻¹ + s⁻¹)⁻¹ (volume.restrict W₀) +
          eLpNorm ξ s (volume.restrict W₀)))) := by gcongr
    -- the comparison of `L^{r'}(W₀)` with `Lʳ(W₀)`
    _ ≤ C₁ * (a + CS * (C₀ * (c * a + b))) := by
      gcongr
      exacts [(hc η).trans (by gcongr; exact eLpNorm_mono_measure _ hμ₀),
        eLpNorm_mono_measure _ hμ₀]
    _ = C₁ * (a + CS * C₀ * (c * a + b)) := by ring
    _ ≤ C₁ * (1 + CS * C₀ * c + CS * C₀) * (a + b) := mul_add_mul_le_mul_mul_add _ _ _ _ _
    _ = ↑(C₁ * (1 + CS * C₀ * c + CS * C₀)) * (a + b) := by push_cast; ring

/-- The estimate ladder, by induction on the number `n` of rungs: if `1/s ≤ 1/q` and
`1/s ≤ 1/r - 1/p + n d` with `d = (1/2 - 1/p) / 2`, the estimate holds for solutions in
`Lˢ_loc`. -/
private theorem hasCREstimate_of_inv_le_add_mul [FiniteDimensional ℝ V] (hp : 2 < p)
    (hpq : p⁻¹ + q⁻¹ < 1) (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p) (M : ℝ≥0) (n : ℕ) :
    ∀ (Ω : Opens ℂ) (s : ℝ≥0∞) (U : Set ℂ), s⁻¹ ≤ q⁻¹ →
      s⁻¹ ≤ r⁻¹ - p⁻¹ + n * ((2⁻¹ - p⁻¹) / 2) → IsCompact (closure U) → closure U ⊆ Ω →
      HasCREstimate V p r s M Ω U := by
  set d : ℝ≥0∞ := (2⁻¹ - p⁻¹) / 2
  induction n with
  | zero =>
    intro Ω s U _ hsn hUc hUΩ
    rw [Nat.cast_zero, zero_mul, add_zero] at hsn
    exact exists_eLpNormWkp_one_le_of_isWeakCRSolution hp
      (add_le_of_le_tsub_left_of_le (ENNReal.inv_le_inv.2 hrp) hsn) hr hr_top hUc hUΩ M
  | succ n ih =>
    intro Ω s U hsq hsn hUc hUΩ
    by_cases hsr : p⁻¹ + s⁻¹ ≤ r⁻¹
    · exact exists_eLpNormWkp_one_le_of_isWeakCRSolution hp hsr hr hr_top hUc hUΩ M
    rw [not_le] at hsr
    have hr'1 : 1 < (p⁻¹ + s⁻¹)⁻¹ := ENNReal.one_lt_inv.2 ((add_le_add le_rfl hsq).trans_lt hpq)
    obtain ⟨s', hs's, hest⟩ :=
      exists_inv_le_inv_sub_and_eLpNorm_le_mul_eLpNormWkp_one (F := V) hp hr'1.le
    refine hasCREstimate_of_rung hp hr_top M hr'1
      (ENNReal.inv_le_inv.1 (by rw [inv_inv]; exact hsr.le)) hest
      (fun Ω' U' hU'c hU'Ω' => ih Ω' s' U' (hs's.trans (tsub_le_self.trans hsq)) ?_ hU'c hU'Ω')
      hUc hUΩ
    refine hs's.trans ?_
    rw [tsub_le_iff_right]
    calc s⁻¹ ≤ r⁻¹ - p⁻¹ + ↑(n + 1) * d := hsn
      _ = r⁻¹ - p⁻¹ + ↑n * d + d := by push_cast; ring

/-- **The interior `W^{1,r}` estimate** (McDuff–Salamon, Lemmas B.4.4 and B.4.6). Let `V` be
finite-dimensional, `p > 2`, `1/p + 1/q < 1`, `1 < r < ∞` and `r ≤ p`, let `U` have compact
closure in `Ω`, and let `M ≥ 0`. There is a constant `C` such that for all coefficients
`J ∈ W^{1,p}(Ω)` with `J² = -1` almost everywhere and `S ∈ Lᵖ(Ω)` with `‖J‖_{W^{1,p}(Ω)} ≤ M` and
`‖S‖_{Lᵖ(Ω)} ≤ M`, every weak solution `ξ ∈ L^q_loc` of `∂_s ξ + J ∂_t ξ + S ξ = η` on `Ω` with
`η ∈ Lʳ_loc` satisfies `‖ξ‖_{W^{1,r}(U)} ≤ C (‖η‖_{Lʳ(Ω)} + ‖ξ‖_{L^q(Ω)})`.

This is the estimate accompanying `TauCeti.IsWeakCRSolution.memWkpLoc_one_of_le`: taking `r = q`
when `q ≤ p` and `q < ∞` gives `‖ξ‖_{W^{1,q}(U)} ≤ C (‖η‖_{L^q(Ω)} + ‖ξ‖_{L^q(Ω)})`. The constant
depends only on `p`, `q`, `r`, `U`, `Ω`, `V` and `M`, so one constant serves every pair `(J, S)`
in a bounded set. -/
theorem exists_eLpNormWkp_one_le_of_isWeakCRSolution_of_le [FiniteDimensional ℝ V] (hp : 2 < p)
    (hpq : p⁻¹ + q⁻¹ < 1) (hr : 1 < r) (hr_top : r ≠ ⊤) (hrp : r ≤ p) {U : Set ℂ}
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (J S : ℂ → V →L[ℝ] V) (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (ξ η : ℂ → V),
      IsWeakCRSolution q Ω J DJ S ξ η → IsSobolevCRCoefficients p Ω J DJ S →
      (∀ᵐ z ∂volume.restrict Ω, J z * J z = -1) → eLpNormWkp p Ω 1 J ≤ M →
      eLpNorm S p (volume.restrict Ω) ≤ M → MemLpLoc r Ω η →
      eLpNormWkp r U 1 ξ ≤ C * (eLpNorm η r (volume.restrict Ω) +
        eLpNorm ξ q (volume.restrict Ω)) := by
  have hd : 0 < (2⁻¹ - p⁻¹) / 2 :=
    ENNReal.div_pos (tsub_pos_of_lt (ENNReal.inv_lt_inv.2 hp)).ne' ENNReal.ofNat_ne_top
  have hq_top : q⁻¹ ≠ ⊤ := ((le_add_self.trans_lt hpq).trans ENNReal.one_lt_top).ne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hq_top hd.ne')
  exact hasCREstimate_of_inv_le_add_mul hp hpq hr hr_top hrp M n Ω q U le_rfl
    (((ENNReal.div_le_iff hd.ne' (ENNReal.div_ne_top (by finiteness) two_ne_zero)).1
      hn.le).trans le_add_self) hUc hUΩ

end TauCeti

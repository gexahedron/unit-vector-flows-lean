/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import JainFirst.UniformHigherJetInterior
public import JainFirst.UniformHigherJetComposition
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
import all JainFirst.CompactnessG3bBootstrap
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Invariance
import TauCeti.Analysis.Sobolev.Local.Morrey.Higher
import TauCeti.Data.ENNReal.Holder

/-!
# Uniform nonlinear interior estimates from gradient bounds

The coefficients frozen along a sequence of weak solutions are controlled by the
quantitative composition bound, so the uniform linear estimates give every
Sobolev order. The weak-gradient hypothesis follows from classical local gradient
bounds. Selected proofs are backported from Tau Ceti commit
`0be4294580a29a23dc04f8d6dc5c80ba83a11ea5`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

private theorem ENNReal.inv_add_inv_lt_one_of_two_lt {p : ℝ≥0∞} (hp : 2 < p) :
    p⁻¹ + p⁻¹ < 1 := by
  rw [← ENNReal.inv_two_add_inv_two]
  exact ENNReal.add_lt_add (ENNReal.inv_lt_inv.2 hp) (ENNReal.inv_lt_inv.2 hp)

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Opens ℂ}

/-! ### The linear equation -/

/-- **Interior estimates for `∂ₛu + A ∂ₜu = f`.** Let `V` be a finite-dimensional real normed
space, `p > 2` finite and `k : ℕ`, and let `U` have compact closure contained in `Ω`. For every `M`
there is a constant `C` such that every weak solution `u` on `Ω` of `∂ₛu + A ∂ₜu = f` with
`A² = -1`, `‖A‖_{W^{max k 1, p}(Ω)} ≤ M` and `f ∈ W^{k,p}_loc(Ω)` satisfies
`‖u‖_{W^{k+1,p}(U)} ≤ C (‖f‖_{W^{k,p}(Ω)} + ‖u‖_{Lᵖ(Ω)})`. This is `TauCeti.crInteriorEstimate`
with `S = 0` and `q = p`, applied on a Euclidean model of `V`. -/
theorem exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn {p : ℝ≥0} (hp : 2 < p) (k : ℕ)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) (M : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (A : ℂ → V →L[ℝ] V) (f u : ℂ → V),
      IsWeakCauchyRiemannOn p Ω (fun z _ => A z) (fun z _ => f z) u →
      (∀ᵐ z ∂volume.restrict Ω, A z * A z = -1) → eLpNormWkp p Ω (max k 1) A ≤ M →
      MemWkpLoc p Ω k f →
      eLpNormWkp p U (k + 1) u ≤ C * (eLpNormWkp p Ω k f + eLpNorm u p (volume.restrict Ω)) := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let e : V ≃L[ℝ] E := toEuclidean
  let c : (V →L[ℝ] V) →L[ℝ] (E →L[ℝ] E) :=
    (e.conjContinuousAlgEquiv.toContinuousLinearEquiv :
      (V →L[ℝ] V) ≃L[ℝ] (E →L[ℝ] E)).toContinuousLinearMap
  obtain ⟨C, hC⟩ := crInteriorEstimate_iff.1 (crInteriorEstimate (V := E) hp
    (ENNReal.inv_add_inv_lt_one_of_two_lt (by exact_mod_cast hp)) le_rfl k hUc hUΩ (‖c‖₊ * M))
  refine ⟨‖(e.symm : E →L[ℝ] V)‖₊ * C * ‖(e : V →L[ℝ] E)‖₊, fun A f u h hA2 hA hf => ?_⟩
  -- Transport the equation to `E`, where the linear theory applies.
  have hcA (z : ℂ) : c (A z) = (e : V →L[ℝ] E) ∘L A z ∘L (e.symm : E →L[ℝ] V) := by
    simp [c, ← ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  have hA' : eLpNormWkp p Ω (max k 1) (fun z => c (A z)) ≤ ↑(‖c‖₊ * M) :=
    (eLpNormWkp_clm_comp_le c).trans (by rw [eNorm_eq_nnNorm, ENNReal.coe_mul]; gcongr)
  have hA1 : MemWkpLoc p Ω 1 (fun z => c (A z)) :=
    (memWkpLoc_of_eLpNormWkp_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hA')).of_le
      (le_max_right k 1)
  obtain ⟨DA, hDA, hDAk⟩ := hA1.exists_weakFDeriv_of_isOpen
  have hc : IsSobolevCRCoefficients p Ω (fun z => c (A z)) DA 0 :=
    ⟨hDA, hA1.memLpLoc, hDAk.memLpLoc, memLpLoc_zero⟩
  have h' : IsWeakCauchyRiemannOn p Ω (fun z _ => c (A z)) (fun z _ => e (f z))
      (fun z => e (u z)) := by
    simpa only [hcA, ContinuousLinearEquiv.symm_apply_apply] using h.continuousLinearEquiv_comp e
  have hA2' : ∀ᵐ z ∂volume.restrict Ω, c (A z) * c (A z) = -1 := by
    filter_upwards [hA2] with z hz
    -- `c` is the algebra equivalence `e.conjContinuousAlgEquiv`, read as a linear map.
    have h := congrArg e.conjContinuousAlgEquiv hz
    rwa [map_mul, map_neg, map_one] at h
  have hest := hC _ 0 DA _ _ (h'.isWeakCRSolution hp.le hc (hf.clm_comp (e : V →L[ℝ] E)).memLpLoc)
    hc hA2' hA' (by simp [eLpNormWkp_zero_fun])
    (hf.clm_comp (e : V →L[ℝ] E))
  -- Transport the estimate back to `V`.
  have hf' := eLpNormWkp_clm_comp_le (p := p) (U := Ω) (k := k) (e : V →L[ℝ] E) (f := f)
  have hu' := eLpNormWkp_clm_comp_le (p := p) (U := Ω) (k := 0) (e : V →L[ℝ] E) (f := u)
  rw [eLpNormWkp_zero, eLpNormWkp_zero] at hu'
  calc
    _ = eLpNormWkp p U (k + 1) (fun z => (e.symm : E →L[ℝ] V) (e (u z))) := by simp
    _ ≤ ‖(e.symm : E →L[ℝ] V)‖ₑ * eLpNormWkp p U (k + 1) (fun z => e (u z)) :=
      eLpNormWkp_clm_comp_le _
    _ ≤ ‖(e.symm : E →L[ℝ] V)‖ₑ * (C * (‖(e : V →L[ℝ] E)‖ₑ * eLpNormWkp p Ω k f +
        ‖(e : V →L[ℝ] E)‖ₑ * eLpNorm u p (volume.restrict Ω))) := by
      gcongr
      exact hest.trans (by gcongr <;> assumption)
    _ = _ := by simp only [eNorm_eq_nnNorm, ENNReal.coe_mul]; ring

/-! ### Uniform estimates -/

omit [FiniteDimensional ℝ V] in
/-- Bounds for the `u n` in `W^{k,p}(W)`, for `W` with compact closure, bound the graphs
`z ↦ (z, u n z)` in `W^{k,p}(W)`: their norms are at most that of `z ↦ (z, 0)` plus that of
`u n`. -/
private theorem exists_eLpNormWkp_graph_le [CompleteSpace V] {p : ℝ≥0∞} (hp : 1 ≤ p) (k : ℕ)
    {W : Set ℂ} (hWc : IsCompact (closure W)) {u : ℕ → ℂ → V} {R : ℝ≥0}
    (hR : ∀ n, eLpNormWkp p W k (u n) ≤ R) :
    ∃ X : ℝ≥0, ∀ n, 1 + eLpNormWkp p W k (fun z => ((z, u n z) : ℂ × V)) ≤ X := by
  set G₀ := eLpNormWkp p W k (fun z => ((z, 0) : ℂ × V))
  have hG₀ : G₀ ≠ ∞ := ((contDiff_id.prodMk contDiff_const).memWkpLoc (U := univ) (k := k)
    (p := p)).eLpNormWkp_ne_top_of_isCompact (subset_univ _) hWc |> ne_top_of_le_ne_top <|
      eLpNormWkp_mono_set subset_closure
  refine ⟨1 + G₀.toNNReal + R, fun n => ?_⟩
  have h : (fun z => ((z, u n z) : ℂ × V)) =
      (fun z => ((z, 0) : ℂ × V)) + fun z => ContinuousLinearMap.inr ℝ ℂ V (u n z) := by
    funext z; simp
  rw [h, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_toNNReal hG₀, add_assoc]
  exact add_le_add le_rfl ((eLpNormWkp_add_le hp).trans (add_le_add le_rfl
    ((eLpNormWkp_clm_comp_le_of_norm_le_one _ (ContinuousLinearMap.norm_inr_le_one ℝ ℂ V)).trans
      (hR n))))

/-- **The frozen coefficients along a family of graphs.** For `W₁` with compact closure in `W`,
`B` and `X`, one constant `C` bounds `‖g (z, u z)‖_{W^{m+1,p}(W₁)}` for every `g : ℂ × V → G` of
class `C^{m+1}` whose derivatives of orders at most `m + 1` are bounded by `B` on a set `L`, and
every `u` continuous on `W` whose graph over `W` lies in `L` and has `W^{m+1,p}(W)` size at most
`X - 1`. This is `TauCeti.exists_eLpNormWkp_succ_comp_le_of_norm_le` along graphs. -/
private theorem exists_eLpNormWkp_comp_graph_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {p : ℝ≥0} (hp : 2 < p) (m : ℕ) {W : Opens ℂ}
    {W₁ : Set ℂ} (hW₁c : IsCompact (closure W₁)) (hW₁W : closure W₁ ⊆ W) (L : Set (ℂ × V))
    (B : ℝ) (X : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (g : ℂ × V → G) (u : ℂ → V), ContDiff ℝ (m + 1) g → ContinuousOn u W →
      (∀ z ∈ W, (z, u z) ∈ L) → (∀ i ≤ m + 1, ∀ x ∈ L, ‖iteratedFDeriv ℝ i g x‖ ≤ B) →
      1 + eLpNormWkp p W (m + 1) (fun z => ((z, u z) : ℂ × V)) ≤ X →
      eLpNormWkp p W₁ (m + 1) (fun z => g (z, u z)) ≤ C := by
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_comp_le_of_norm_le (F := ℂ × V) (G := G) (Ω := W) hp
    m B.toNNReal hW₁c hW₁W
  refine ⟨C * X ^ (m + 1), fun g u hg hu hL hgB hX => (hC g univ _ isOpen_univ hg.contDiffOn
    (continuousOn_id.prodMk hu) (mapsTo_univ _ _) fun z hz i hi =>
      (hgB i hi _ (hL z hz)).trans (Real.le_coe_toNNReal B)).trans ?_⟩
  push_cast
  gcongr
  exact hX

/-- The step of the uniform estimates: bounds for the `u n` in `W^{m+1,p}` on every set with
compact closure in `Ω` give bounds in `W^{m+2,p}`, for data of class `C^{m+1}` whose derivatives
of orders at most `m + 1` are bounded on compact sets uniformly in `n`. -/
private theorem exists_eLpNormWkp_add_two_le {p : ℝ≥0} (hp : 2 < p) {m : ℕ}
    {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ (m + 1) (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ (m + 1) (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ m + 1, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ m + 1, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (ih : ∀ U : Set ℂ, IsCompact (closure U) → closure U ⊆ Ω →
      ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U (m + 1) (u n) ≤ R)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U (m + 2) (u n) ≤ R := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  obtain ⟨W, hUW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hUc hUΩ
  obtain ⟨W₁, hUW₁, hW₁W, hW₁c⟩ := Opens.exists_between_and_isCompact_closure hUc hUW
  have hW₁le : (W₁ : Set ℂ) ⊆ W := subset_closure.trans hW₁W
  have hWle : (W : Set ℂ) ⊆ Ω := subset_closure.trans hWΩ
  obtain ⟨R, hR⟩ := ih W hWc hWΩ
  obtain ⟨K', hK', hK'u⟩ := hK _ hWΩ hWc
  obtain ⟨BJ, hBJ⟩ := hBJ _ (hWc.prod hK')
  obtain ⟨Bη, hBη⟩ := hBη _ (hWc.prod hK')
  -- The graphs `z ↦ (z, u n z)` are bounded in `W^{m+1,p}(W)` and take values in
  -- `closure W ×ˢ K'`, where the derivatives of the data are bounded.
  obtain ⟨X, hX⟩ := exists_eLpNormWkp_graph_le (by exact_mod_cast (one_lt_two.trans hp).le)
    (m + 1) hWc hR
  have hgB (n : ℕ) (z : ℂ) (hz : z ∈ W) : (z, u n z) ∈ closure (W : Set ℂ) ×ˢ K' :=
    ⟨subset_closure hz, hK'u n (subset_closure hz)⟩
  obtain ⟨CJ, hCJ⟩ := exists_eLpNormWkp_comp_graph_le (V := V) (G := V →L[ℝ] V) hp m hW₁c hW₁W _
    BJ X
  obtain ⟨Cη, hCη⟩ := exists_eLpNormWkp_comp_graph_le (V := V) (G := V) hp m hW₁c hW₁W _ Bη X
  set M : ℝ≥0 := CJ + Cη
  obtain ⟨C, hC⟩ := exists_eLpNormWkp_succ_le_of_isWeakCauchyRiemannOn (V := V) hp (m + 1) hUc
    hUW₁ M
  refine ⟨C * (M + R), fun n => ?_⟩
  -- The frozen coefficients are bounded in `W^{m+1,p}(W₁)` by `M`.
  have huW := (hu n).continuousOn.mono hWle
  have hA : eLpNormWkp p W₁ (m + 1) (fun z => J n z (u n z)) ≤ M :=
    (hCJ _ _ (hJ n) huW (hgB n) (hBJ n) (hX n)).trans (by simp [M])
  have hf : eLpNormWkp p W₁ (m + 1) (fun z => η n z (u n z)) ≤ M :=
    (hCη _ _ (hη n) huW (hgB n) (hBη n) (hX n)).trans (by simp [M])
  have hsol : IsWeakCauchyRiemannOn p W₁ (fun z _ => J n z (u n z)) (fun z _ => η n z (u n z))
      (u n) := (isWeakCauchyRiemannOn_congr_ae (J' := fun z _ => J n z (u n z))
        (η' := fun z _ => η n z (u n z)) (.of_forall fun _ => rfl)
        (.of_forall fun _ => rfl)).1 ((hu n).mono (hW₁le.trans hWle))
  refine (hC _ _ _ hsol (ae_mono (Measure.restrict_mono (hW₁le.trans hWle) le_rfl) (hJ2 n))
    (by rwa [max_eq_left (by omega)])
    (memWkpLoc_of_eLpNormWkp_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top hf))).trans ?_
  push_cast
  gcongr
  exact eLpNorm_le_eLpNormWkp.trans ((eLpNormWkp_mono_set hW₁le).trans (hR n))

/-- On a set `W` of finite measure, one constant bounds the `Lᵖ(W)` norms of all maps whose norm
is at most `r` almost everywhere on `W`: `volume W ^ (1 / p) * r` will do. -/
private theorem exists_eLpNorm_le_of_ae_norm_le {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {W : Set ℂ} (hW : volume W ≠ ∞) (r : ℝ) :
    ∃ c : ℝ≥0, ∀ f : ℂ → E, AEStronglyMeasurable f (volume.restrict W) →
      (∀ᵐ z ∂volume.restrict W, ‖f z‖ ≤ r) → eLpNorm f p (volume.restrict W) ≤ c := by
  have hA : volume W ^ p.toReal⁻¹ * ENNReal.ofReal r ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hW) ENNReal.ofReal_ne_top
  refine ⟨(volume W ^ p.toReal⁻¹ * ENNReal.ofReal r).toNNReal, fun f hf hfr => ?_⟩
  rw [ENNReal.coe_toNNReal hA]
  simpa [Measure.restrict_apply_univ] using eLpNorm_le_of_ae_bound (p := p) hf hfr

omit [FiniteDimensional ℝ V] in
/-- The base of the uniform estimates: images of compact sets in one compact set and bounds for
the weak derivatives in `Lᵖ` give bounds in `W^{1,p}(U)` for `U` with compact closure in `Ω`. -/
private theorem exists_eLpNormWkp_one_le {p : ℝ≥0∞} {u : ℕ → ℂ → V}
    (hu : ∀ n, ContinuousOn (u n) Ω)
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧ eLpNorm D p (volume.restrict W) ≤ c)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U 1 (u n) ≤ R := by
  obtain ⟨W, hUW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hUc hUΩ
  obtain ⟨K', hK', hK'u⟩ := hK _ hWΩ hWc
  obtain ⟨r, hr⟩ := hK'.isBounded.exists_norm_le
  obtain ⟨c, hc⟩ := hd W hWc hWΩ
  obtain ⟨c₀, hc₀⟩ := exists_eLpNorm_le_of_ae_norm_le (E := V) (p := p)
    ((measure_mono subset_closure).trans_lt hWc.measure_lt_top).ne r
  refine ⟨c₀ + c, fun n => ?_⟩
  obtain ⟨D, hD, hDc⟩ := hc n
  refine (eLpNormWkp_mono_set (subset_closure.trans hUW)).trans
    ((eLpNormWkp_succ_le (k := 0) (by rwa [Opens.interior_coe])).trans ?_)
  rw [eLpNormWkp_zero, ENNReal.coe_add]
  exact add_le_add (hc₀ _
    (((hu n).mono (subset_closure.trans hWΩ)).aestronglyMeasurable W.isOpen.measurableSet)
    ((ae_restrict_mem W.isOpen.measurableSet).mono
      fun z hz => hr _ (hK'u n (subset_closure hz)))) hDc

/-- **Uniform estimates for the nonlinear Cauchy–Riemann equation** (McDuff–Salamon,
Theorem B.4.2 and Remark B.4.3, planar interior case). Let `2 < p < ∞` and `ℓ : ℕ`. Let
`J n : ℂ → V → End V` and `η n : ℂ → V → V` be of class `C^ℓ` jointly in `(z, x)`, with
derivatives of orders at most `ℓ` bounded on each compact set uniformly in `n`, and let `u n` be
weak solutions of `∂ₛu + J n (z, u) ∂ₜu = η n (z, u)` on `Ω` with `J n (z, u n z)² = -1` almost
everywhere. Suppose that the images under the `u n` of each compact `K ⊆ Ω` lie in one compact
set, and that on each open `W` with compact closure in `Ω` the weak derivatives of the `u n` are
bounded in `Lᵖ(W)`. Then on every `U` with compact closure in `Ω` the `u n` are bounded in
`W^{ℓ+1,p}(U)`. -/
theorem exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤)
    {ℓ : ℕ} {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hd : ∀ W : Opens ℂ, IsCompact (closure (W : Set ℂ)) → closure (W : Set ℂ) ⊆ Ω →
      ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧ eLpNorm D p (volume.restrict W) ≤ c)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U (ℓ + 1) (u n) ≤ R := by
  lift p to ℝ≥0 using hp'
  have hp2 : 2 < p := by exact_mod_cast hp
  suffices ∀ m ≤ ℓ, ∀ U : Set ℂ, IsCompact (closure U) → closure U ⊆ Ω →
      ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U (m + 1) (u n) ≤ R from this ℓ le_rfl U hUc hUΩ
  intro m hm
  induction m with
  | zero =>
    exact fun U hUc hUΩ => exists_eLpNormWkp_one_le (fun n => (hu n).continuousOn) hK hd hUc hUΩ
  | succ m ih =>
    have hmℓ : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hm
    intro U hUc hUΩ
    exact exists_eLpNormWkp_add_two_le hp2 (fun n => by exact_mod_cast (hJ n).of_le hmℓ)
      (fun n => by exact_mod_cast (hη n).of_le hmℓ)
      (fun L hL => (hBJ L hL).imp fun B hB n i hi => hB n i (by omega))
      (fun L hL => (hBη L hL).imp fun B hB n i hi => hB n i (by omega)) hJ2 hu hK
      (ih (by omega)) hUc hUΩ

omit [FiniteDimensional ℝ V] in
/-- **Gradient bounds bound the weak derivatives in `Lᵖ`.** If the maps `u n` are `C¹` on `Ω` and
their classical derivatives are bounded on each compact subset of `Ω` uniformly in `n`, then on each
open `W` with compact closure in `Ω` the `u n` have weak derivatives bounded in `Lᵖ(W)` uniformly
in `n`, namely their classical derivatives. This is the derivative hypothesis of the compactness
theorems above. -/
theorem exists_forall_hasWeakFDerivOn_eLpNorm_le_of_norm_fderiv_le [CompleteSpace V] {p : ℝ≥0∞}
    {u : ℕ → ℂ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) Ω)
    (hC : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ C : ℝ, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (u n) z‖ ≤ C)
    (W : Opens ℂ) (hWc : IsCompact (closure (W : Set ℂ))) (hWΩ : closure (W : Set ℂ) ⊆ Ω) :
    ∃ c : ℝ≥0, ∀ n, ∃ D, HasWeakFDerivOn volume W (u n) D ∧
      eLpNorm D p (volume.restrict W) ≤ c := by
  obtain ⟨C, hC⟩ := hC _ hWΩ hWc
  obtain ⟨c, hc⟩ := exists_eLpNorm_le_of_ae_norm_le (E := ℂ →L[ℝ] V) (p := p)
    ((measure_mono subset_closure).trans_lt hWc.measure_lt_top).ne C
  have huW (n : ℕ) : ContDiffOn ℝ 1 (u n) W := (hu n).mono (subset_closure.trans hWΩ)
  exact ⟨c, fun n => ⟨fderiv ℝ (u n), (huW n).hasWeakFDerivOn_fderiv, hc _
    (((huW n).continuousOn_fderiv_of_isOpen W.isOpen le_rfl).aestronglyMeasurable
      W.isOpen.measurableSet)
    ((ae_restrict_mem W.isOpen.measurableSet).mono fun z hz => hC n z (subset_closure hz))⟩⟩

/-- Uniform nonlinear interior estimates under classical compact gradient bounds.
The Sobolev derivative bounds are derived from the classical derivatives, and the
frozen-coefficient bounds are derived by the quantitative nonlinear induction. -/
theorem exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn_of_norm_fderiv_le
    {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {J : ℕ → ℂ → V → V →L[ℝ] V} {η : ℕ → ℂ → V → V} {u : ℕ → ℂ → V}
    (hJ : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => J n x.1 x.2))
    (hη : ∀ n, ContDiff ℝ ℓ (fun x : ℂ × V => η n x.1 x.2))
    (hBJ : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => J n x.1 x.2) x‖ ≤ B)
    (hBη : ∀ L : Set (ℂ × V), IsCompact L → ∃ B : ℝ, ∀ n, ∀ i ≤ ℓ, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ i (fun x : ℂ × V => η n x.1 x.2) x‖ ≤ B)
    (hJ2 : ∀ n, ∀ᵐ z ∂volume.restrict Ω, J n z (u n z) * J n z (u n z) = -1)
    (hu : ∀ n, IsWeakCauchyRiemannOn p Ω (J n) (η n) (u n))
    (hK : ∀ K ⊆ (Ω : Set ℂ), IsCompact K → ∃ K' : Set V, IsCompact K' ∧ ∀ n, MapsTo (u n) K K')
    (hC : ∀ K ⊆ (Ω : Set ℂ), IsCompact K →
      ∃ C : ℝ, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (u n) z‖ ≤ C)
    {U : Set ℂ} (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω) :
    ∃ R : ℝ≥0, ∀ n, eLpNormWkp p U (ℓ + 1) (u n) ≤ R := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  apply exists_eLpNormWkp_le_of_isWeakCauchyRiemannOn hp hp' hJ hη hBJ hBη hJ2 hu hK
    (exists_forall_hasWeakFDerivOn_eLpNorm_le_of_norm_fderiv_le (fun n => ?_) hC) hUc hUΩ
  exact (contDiffOn_of_isWeakCauchyRiemannOn hp (ℓ := ℓ) isOpen_univ
    (hJ n).contDiffOn (hη n).contDiffOn (fun _ _ => mem_univ _) (hJ2 n) (hu n)).of_le
      (by exact_mod_cast hℓ)

end TauCeti

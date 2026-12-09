/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import JainFirst.UniformEllipticNorm
public import TauCeti.Analysis.Sobolev.Local.Reflection.Bound
import JainFirst.BoundaryBootstrapSupport
import TauCeti.Topology.Sets.Opens

/-!
# Quantitative extension from upper-half windows

The reflection core allows a higher-order Sobolev extension without assuming
symmetry of the original open set. The extension preserves the bound at every
order. Selected proofs are backported from Tau Ceti commit
`0be4294580a29a23dc04f8d6dc5c80ba83a11ea5`.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Filter Complex
open scoped ENNReal NNReal

namespace TauCeti

/-! ### Reflection cores -/

/-- The reflection core of an open set `V ⊆ ℂ`: the points of `V` in the open upper half-plane,
together with the points `z` of `V` whose vertical segment `{imDilation c z | -1 ≤ c ≤ 1}`, from `z`
to its conjugate, lies in `V`. It is open, lies between `V ∩ {0 ≤ im}` and `V`, and is stable under
the dilations by factors in `[-1, 1]` below the real axis
(`TopologicalSpace.Opens.imDilation_mem_reflectionCore`), in particular under the node dilations,
so the higher reflections extend local Sobolev maps from its closed upper half to the whole core. -/
def _root_.TopologicalSpace.Opens.reflectionCore (V : Opens ℂ) : Opens ℂ where
  carrier := (V : Set ℂ) ∩ {z | 0 < z.im} ∪ {z | ∀ c ∈ Icc (-1 : ℝ) 1, imDilation c z ∈ V}
  is_open' := by
    refine (V.isOpen.inter (isOpen_lt continuous_const Complex.continuous_im)).union
      (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    have hc : Continuous fun q : ℂ × ℝ => imDilation q.2 q.1 := by
      have h : Continuous fun q : ℂ × ℝ =>
          (q.1.re : ℂ) + (q.2 * q.1.im : ℝ) * I := by fun_prop
      convert h using 1
      funext q
      apply Complex.ext <;> simp
    exact isCompact_Icc.eventually_forall_of_forall_eventually fun c hcI =>
      hc.continuousAt.preimage_mem_nhds (V.isOpen.mem_nhds (hz c hcI))

/-- The reflection core as a set. -/
theorem _root_.TopologicalSpace.Opens.coe_reflectionCore (V : Opens ℂ) :
    (V.reflectionCore : Set ℂ) =
      (V : Set ℂ) ∩ {z | 0 < z.im} ∪ {z | ∀ c ∈ Icc (-1 : ℝ) 1, imDilation c z ∈ V} :=
  (rfl)

/-- Membership in the reflection core. -/
@[simp]
theorem _root_.TopologicalSpace.Opens.mem_reflectionCore {V : Opens ℂ} {z : ℂ} :
    z ∈ V.reflectionCore ↔ (z ∈ V ∧ 0 < z.im) ∨ ∀ c ∈ Icc (-1 : ℝ) 1, imDilation c z ∈ V :=
  Iff.rfl

/-- The reflection core of `V` lies in `V`. -/
theorem _root_.TopologicalSpace.Opens.reflectionCore_le (V : Opens ℂ) : V.reflectionCore ≤ V := by
  intro z hz
  rcases Opens.mem_reflectionCore.1 hz with hz | hz
  · exact hz.1
  · simpa using hz 1 ⟨by norm_num, le_rfl⟩

/-- The reflection core is monotone. -/
theorem _root_.TopologicalSpace.Opens.reflectionCore_mono {V W : Opens ℂ} (h : V ≤ W) :
    V.reflectionCore ≤ W.reflectionCore := fun _ hz =>
  Opens.mem_reflectionCore.2 <| (Opens.mem_reflectionCore.1 hz).imp
    (fun hz => ⟨h hz.1, hz.2⟩) fun hz c hc => h (hz c hc)

/-- The reflection core of `V` contains `V ∩ {0 ≤ im}`: points on the real axis are fixed by the
normal dilations. -/
theorem _root_.TopologicalSpace.Opens.inter_setOf_im_nonneg_subset_reflectionCore (V : Opens ℂ) :
    (V : Set ℂ) ∩ {z | 0 ≤ z.im} ⊆ V.reflectionCore := by
  rintro z ⟨hzV, hz⟩
  change 0 ≤ z.im at hz
  rw [SetLike.mem_coe, Opens.mem_reflectionCore]
  rcases hz.lt_or_eq with hpos | hzero
  · exact Or.inl ⟨hzV, hpos⟩
  · exact Or.inr fun c _ => by rwa [imDilation_of_im_eq_zero c hzero.symm]

/-- The vertical segment from a point of the reflection core on or below the real axis to its
conjugate lies in the original set. -/
theorem _root_.TopologicalSpace.Opens.imDilation_mem_of_mem_reflectionCore {V : Opens ℂ} {z : ℂ}
    (hz : z ∈ V.reflectionCore) (him : z.im ≤ 0) {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    imDilation c z ∈ V :=
  (Opens.mem_reflectionCore.1 hz).resolve_left (fun h => not_lt.2 him h.2) c hc

/-- **Characterisation of the reflection core.** An open set `W` lies in the reflection core of `V`
exactly when it lies in `V` and the vertical segment from each of its points on or below the real
axis to the conjugate point lies in `V`. So the reflection core is the largest open subset of `V`
with this property. -/
theorem _root_.TopologicalSpace.Opens.le_reflectionCore_iff {V W : Opens ℂ} :
    W ≤ V.reflectionCore ↔
      W ≤ V ∧ ∀ z ∈ W, z.im ≤ 0 → ∀ c ∈ Icc (-1 : ℝ) 1, imDilation c z ∈ V := by
  refine ⟨fun h => ⟨h.trans V.reflectionCore_le, fun _ hz him _ hc =>
    Opens.imDilation_mem_of_mem_reflectionCore (h hz) him hc⟩, fun ⟨hWV, h⟩ z hz => ?_⟩
  rcases lt_or_ge 0 z.im with him | him
  · exact Opens.mem_reflectionCore.2 (Or.inl ⟨hWV hz, him⟩)
  · exact Opens.mem_reflectionCore.2 (Or.inr (h z hz him))

/-- The reflection core is stable under the dilations by factors in `[-1, 1]` below the real
axis. -/
theorem _root_.TopologicalSpace.Opens.imDilation_mem_reflectionCore {V : Opens ℂ} {c : ℝ}
    (hc : c ∈ Icc (-1 : ℝ) 1) {z : ℂ} (hz : z ∈ V.reflectionCore) (him : z.im ≤ 0) :
    imDilation c z ∈ V.reflectionCore := by
  refine Opens.mem_reflectionCore.2 (Or.inr fun c' hc' => ?_)
  have hcc : |c' * c| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.2 hc') (abs_le.2 hc) (abs_nonneg _) zero_le_one).trans
      (one_mul 1).le
  rw [imDilation_imDilation]
  exact Opens.imDilation_mem_of_mem_reflectionCore hz him (abs_le.1 hcc)

/-- Taking the reflection core is idempotent. -/
@[simp]
theorem _root_.TopologicalSpace.Opens.reflectionCore_reflectionCore (V : Opens ℂ) :
    V.reflectionCore.reflectionCore = V.reflectionCore := by
  refine le_antisymm V.reflectionCore.reflectionCore_le fun z hz => ?_
  rcases lt_or_ge 0 z.im with h | h
  · exact Opens.mem_reflectionCore.2 (Or.inl ⟨hz, h⟩)
  · exact Opens.mem_reflectionCore.2
      (Or.inr fun c hc => Opens.imDilation_mem_reflectionCore hc hz h)

/-- The reflection core of `V` has the same upper half as `V`. -/
@[simp]
theorem _root_.TopologicalSpace.Opens.upperHalf_reflectionCore (V : Opens ℂ) :
    V.reflectionCore.upperHalf = V.upperHalf := by
  refine le_antisymm (Opens.upperHalf_mono V.reflectionCore_le) fun z hz => ?_
  obtain ⟨hzV, h⟩ := Opens.mem_upperHalf.1 hz
  exact Opens.mem_upperHalf.2 ⟨Opens.mem_reflectionCore.2 (Or.inl ⟨hzV, h⟩), h⟩

/-- The reflection core of `V` meets the closed upper half-plane in `V ∩ {0 ≤ im}`. -/
@[simp]
theorem _root_.TopologicalSpace.Opens.coe_reflectionCore_inter_setOf_im_nonneg (V : Opens ℂ) :
    (V.reflectionCore : Set ℂ) ∩ {z | 0 ≤ z.im} = (V : Set ℂ) ∩ {z | 0 ≤ z.im} :=
  (inter_subset_inter_left _ V.reflectionCore_le).antisymm
    (subset_inter V.inter_setOf_im_nonneg_subset_reflectionCore inter_subset_right)

/-- Closing an upper-half window keeps it in the closed upper half-plane. -/
private theorem closure_inter_setOf_im_nonneg_subset {Ω : Opens ℂ} {U : Set ℂ}
    (hUΩ : closure U ⊆ Ω) : closure (U ∩ {z | 0 ≤ z.im}) ⊆
    (Ω : Set ℂ) ∩ {z | 0 ≤ z.im} :=
  subset_inter ((closure_mono inter_subset_left).trans hUΩ)
    (closure_minimal inter_subset_right (isClosed_le continuous_const Complex.continuous_im))

/-- The closure of `U ∩ {0 ≤ im}` lies in the reflection core of `Ω` when the closure of `U` lies
in `Ω`: it lies in `Ω ∩ {0 ≤ im}` (`TauCeti.closure_inter_setOf_im_nonneg_subset`). -/
theorem _root_.TopologicalSpace.Opens.closure_inter_setOf_im_nonneg_subset_reflectionCore
    {Ω : Opens ℂ} {U : Set ℂ} (hUΩ : closure U ⊆ Ω) :
    closure (U ∩ {z | 0 ≤ z.im}) ⊆ Ω.reflectionCore :=
  (closure_inter_setOf_im_nonneg_subset hUΩ).trans Ω.inter_setOf_im_nonneg_subset_reflectionCore

/-- The closure of the upper half of an open set whose closure lies in `Ω` lies in the reflection
core of `Ω`. -/
theorem _root_.TopologicalSpace.Opens.closure_upperHalf_subset_reflectionCore {Ω W : Opens ℂ}
    (hWΩ : closure (W : Set ℂ) ⊆ Ω) : closure (W.upperHalf : Set ℂ) ⊆ Ω.reflectionCore := by
  exact (closure_mono W.coe_upperHalf_subset).trans
    (Opens.closure_inter_setOf_im_nonneg_subset_reflectionCore (U := (W : Set ℂ)) hWΩ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The reflection agrees with `g` almost everywhere on `U ∩ {0 ≤ im}`, for every set `U`. -/
theorem planarReflection_ae_eq_inter_setOf_im_nonneg (d : Fin k → ℝ) (g : ℂ → F) (U : Set ℂ) :
    planarReflection d g =ᵐ[volume.restrict (U ∩ {z | 0 ≤ z.im})] g :=
  ae_restrict_of_ae_restrict_of_subset inter_subset_right
    (ae_restrict_of_forall_mem (measurableSet_le measurable_const Complex.measurable_im)
      fun _ hz => planarReflection_of_nonneg _ _ hz)

/-- The reflection core is stable under the node dilations below the real axis. -/
theorem _root_.TopologicalSpace.Opens.imDilation_higherReflectionNode_mem_reflectionCore
    {V : Opens ℂ} {n : ℕ} (j : Fin n) {z : ℂ} (hz : z ∈ V.reflectionCore) (him : z.im ≤ 0) :
    imDilation (higherReflectionNode j) z ∈ V.reflectionCore :=
  Opens.imDilation_mem_reflectionCore (abs_le.1 (by
    rw [higherReflectionNode_eq, abs_neg, abs_inv, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by simp))) hz him

/-- The node dilations map the open lower part of a reflection core into the core: the form of the
stability hypothesis taken by `TauCeti.planarReflection` lemmas such as
`TauCeti.continuousOn_planarReflection`. -/
theorem _root_.TopologicalSpace.Opens.imDilation_higherReflectionNode_mem_reflectionCore_of_im_neg
    {V : Opens ℂ} {n : ℕ} : ∀ z ∈ (V.reflectionCore : Set ℂ), z.im < 0 → ∀ j : Fin n,
      imDilation (higherReflectionNode j) z ∈ (V.reflectionCore : Set ℂ) :=
  fun _ hz him j => Opens.imDilation_higherReflectionNode_mem_reflectionCore j hz him.le

/-! ### Reflection near a relatively open subset of the closed upper half-plane -/

/-- **Reflection near a relatively open subset of the closed upper half-plane.** The order-`k`
higher reflection of `u ∈ MemWkpLoc p (Ω ∩ {0 ≤ im}) k` is in `MemWkpLoc p V k` on the reflection
core `V = Ω.reflectionCore`, an open set between `Ω ∩ {0 ≤ im}` and `Ω`. No symmetry of `Ω` is
assumed. -/
theorem MemWkpLoc.planarReflection_higherReflectionCoeff_reflectionCore {p : ℝ≥0∞}
    (hp : 1 ≤ p) {Ω : Opens ℂ} {u : ℂ → F} (hu : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k u) :
    MemWkpLoc p Ω.reflectionCore k (TauCeti.planarReflection (higherReflectionCoeff k) u) :=
  MemWkpLoc.planarReflection_higherReflectionCoeff hp
    Opens.imDilation_higherReflectionNode_mem_reflectionCore_of_im_neg
    (by rwa [Opens.coe_reflectionCore_inter_setOf_im_nonneg])

/-- **The `W^{k,p}` norm of the reflection.** If the node dilations map the lower part of `Ω` into
`Ω`, then for every `u` the `W^{k,p}(Ω)` norm of its order-`k` higher
reflection is at most `higherReflectionBound k p` times the `W^{k,p}(Ω ∩ {0 ≤ im})` norm of `u`.
No membership of `u` is assumed: the bound is trivial when the right side is infinite. -/
theorem eLpNormWkp_planarReflection_higherReflectionCoeff_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Opens ℂ}
    (hΩ : ∀ z ∈ Ω, z.im < 0 → ∀ j : Fin k, imDilation (higherReflectionNode j) z ∈ Ω)
    (u : ℂ → F) :
    eLpNormWkp p Ω k (TauCeti.planarReflection (higherReflectionCoeff k) u) ≤
      higherReflectionBound k p * eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k u := by
  have hC0 : higherReflectionBound k p ≠ 0 := by
    rw [higherReflectionBound_eq]
    exact (zero_lt_one.trans_le le_self_add).ne'
  -- An infinite right side bounds everything; a finite one places `u` in the half-disc class.
  by_cases hu : eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k u = ∞
  · rw [hu, ENNReal.mul_top hC0]
    exact le_top
  have hu := memWkpLoc_of_eLpNormWkp_ne_top hu
  obtain ⟨hR, hchain⟩ := hu.planarReflection_higherReflectionCoeff_bound hp hΩ
  exact hchain.eLpNormWkp_le (higherReflectionBound_ne_top _ _) hC0 hR

/-- **The `W^{k,p}` norm of the reflection on the reflection core.** For every
`u`, the `W^{k,p}` norm of its order-`k` higher reflection on the
reflection core of `Ω` is at most `higherReflectionBound k p` times the `W^{k,p}(Ω ∩ {0 ≤ im})` norm
of `u`. No symmetry of `Ω` is assumed. -/
theorem eLpNormWkp_planarReflection_higherReflectionCoeff_reflectionCore_le
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Opens ℂ} (u : ℂ → F) :
    eLpNormWkp p Ω.reflectionCore k (TauCeti.planarReflection (higherReflectionCoeff k) u) ≤
      higherReflectionBound k p * eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) k u := by
  simpa only [Opens.coe_reflectionCore_inter_setOf_im_nonneg] using
    eLpNormWkp_planarReflection_higherReflectionCoeff_le (Ω := Ω.reflectionCore) hp
      Opens.imDilation_higherReflectionNode_mem_reflectionCore_of_im_neg u

end TauCeti

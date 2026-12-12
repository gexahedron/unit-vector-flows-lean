module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Linarith

/-!
# Tightness from an even index defect

This is the scalar step of `continuation-maps--energy-tightness`. The transverse set
may be either the open or the closed unit interval. All energies use the same
planar volume. The compact sets are chosen in the level frames once and for all,
before taking the eventual bound along the given sequence.
-/

open Filter Function MeasureTheory Set
open scoped Topology

namespace JainFirst.Floer

local notation "Plane" => ℝ × ℝ

/-- Exhaust the complement of the punctures. Its integral is the original
integral because a finite set has zero planar volume. -/
private theorem punctured_exhaustion {S Z : Set Plane} (hS : IsLocallyClosed S)
    (hZ : Z.Finite) {f : Plane → ℝ} (hf : IntegrableOn f S) :
    ∃ K : ℕ → Set Plane, (∀ m, IsCompact (K m) ∧ K m ⊆ S \ Z) ∧
      Tendsto (fun m ↦ ∫ z in K m, f z) atTop (𝓝 (∫ z in S, f z)) := by
  let U := S \ Z
  have hU : IsLocallyClosed U := hS.inter hZ.isClosed.isOpen_compl.isLocallyClosed
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let K (m : ℕ) := (Subtype.val : U → Plane) '' compactCovering U m
  have hc (m : ℕ) : IsCompact (K m) :=
    (isCompact_compactCovering U m).image continuous_subtype_val
  have hm : Monotone K := fun _ _ h ↦ image_mono (compactCovering_subset U h)
  have he : ⋃ m, K m = U := by
    unfold K
    rw [← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_val]
  have hi : IntegrableOn f (⋃ m, K m) := he.symm ▸ hf.mono_set sdiff_subset
  have hnull : volume Z = 0 := by
    rw [Measure.volume_eq_prod]
    exact hZ.measure_zero _
  have hae : (⋃ m, K m) =ᵐ[volume] S := by
    rw [he]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
    simp [U, hz]
  refine ⟨K, fun m ↦ ⟨hc m, (subset_iUnion K m).trans he.subset⟩, ?_⟩
  rw [← setIntegral_congr_set hae]
  exact tendsto_setIntegral_of_monotone (fun m ↦ (hc m).measurableSet) hm hi

variable {ι : Type*} [Fintype ι]

/-- Overlap would bound the distance between two centres by the sum of
the bounds on the first coordinates of their compact sets. -/
private theorem eventually_disjoint_translates (a : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    {C : ι → Set Plane} (hc : ∀ i, IsCompact (C i)) :
    ∀ᶠ n in atTop, Pairwise (Disjoint on fun i ↦
      (fun z : Plane ↦ z + (a i n, 0)) '' C i) := by
  choose R hR using fun i ↦ (hc i).exists_bound_of_continuousOn continuous_fst.continuousOn
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h ↦ (h hij).elim
  filter_upwards [(hsep i j hij).eventually (eventually_gt_atTop (R j + R i))] with n hn
  intro _
  rw [Function.onFun, disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have he' : y.1 + a j n = x.1 + a i n := congrArg Prod.fst he
  have heq : a i n - a j n = y.1 - x.1 := by linarith
  apply (not_lt_of_ge _ hn)
  rw [heq]
  exact (abs_sub _ _).trans (by
    simpa only [Real.norm_eq_abs] using add_le_add (hR j y hy) (hR i x hx))

/-- The energy on the complement is exactly the total minus the sum of
the original density read in the translated frames. -/
private theorem eventually_outside_eq {I : Set ℝ} (a : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    {C : ι → Set Plane} (hc : ∀ i, IsCompact (C i))
    (hsub : ∀ i, C i ⊆ {z : Plane | z.2 ∈ I})
    {e : ℕ → Plane → ℝ} (he : ∀ n, IntegrableOn (e n) {z : Plane | z.2 ∈ I}) :
    ∀ᶠ n in atTop,
      (∫ z in {z : Plane | z.2 ∈ I} \ ⋃ i, (fun w : Plane ↦ w + (a i n, 0)) '' C i, e n z) =
      (∫ z in {z : Plane | z.2 ∈ I}, e n z) - ∑ i, ∫ z in C i, e n (z + (a i n, 0)) := by
  filter_upwards [eventually_disjoint_translates a hsep hc] with n hn
  let V (i : ι) := (fun z : Plane ↦ z + (a i n, 0)) '' C i
  have hm (i : ι) : MeasurableSet (V i) :=
    ((hc i).image (continuous_id.add continuous_const)).measurableSet
  have hs (i : ι) : V i ⊆ {z : Plane | z.2 ∈ I} := by
    rintro _ ⟨x, hx, rfl⟩
    change x.2 + 0 ∈ I
    rw [add_zero]
    exact hsub i hx
  rw [setIntegral_sdiff (MeasurableSet.iUnion hm) (he n) (iUnion_subset hs),
      integral_iUnion_fintype hm hn (fun i ↦ (he n).mono_set (hs i))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htrans : MeasurePreserving (fun z : Plane ↦ z + (a i n, 0)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_add_right _ _
  exact htrans.setIntegral_image_emb
    (Homeomorph.addRight (a i n, (0 : ℝ))).measurableEmbedding (e n) (C i)

section

variable
    {I : Set ℝ} (hI : IsLocallyClosed I)
    (e : ℕ → Plane → ℝ) (f : ι → Plane → ℝ)
    (he : ∀ n, IntegrableOn (e n) {z : Plane | z.2 ∈ I})
    (hf : ∀ i, IntegrableOn (f i) {z : Plane | z.2 ∈ I})
    (a : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    (Z : ι → Set Plane) (hZ : ∀ i, (Z i).Finite)
    (hlocal : ∀ i C, IsCompact C → C ⊆ {z : Plane | z.2 ∈ I} \ Z i →
      Tendsto (fun n ↦ ∫ z in C, e n (z + (a i n, 0))) atTop (𝓝 (∫ z in C, f i z)))
    (q : ℤ)
    (htotal : Tendsto (fun n ↦ ∫ z in {z : Plane | z.2 ∈ I}, e n z) atTop
      (𝓝 ((∑ i, ∫ z in {z : Plane | z.2 ∈ I}, f i z) + Real.pi * (q : ℝ))))

include hI he hf hsep hZ hlocal htotal

/-- Before using the index bound, the outside integral is eventually
less than the energy defect plus any prescribed positive tolerance. -/
private theorem outside_lt_defect_add :
    ∀ ε : ℝ, 0 < ε → ∃ C : ι → Set Plane,
      (∀ i, IsCompact (C i) ∧ C i ⊆ {z : Plane | z.2 ∈ I} \ Z i) ∧
      ∀ᶠ n in atTop, (∫ z in {z : Plane | z.2 ∈ I} \
        ⋃ i, (fun w : Plane ↦ w + (a i n, 0)) '' C i, e n z) < Real.pi * (q : ℝ) + ε := by
  intro ε hε
  let S := {z : Plane | z.2 ∈ I}
  have hS : IsLocallyClosed S := hI.preimage continuous_snd
  choose K hK hlim using fun i ↦ punctured_exhaustion hS (hZ i) (hf i)
  let E := ∑ i, ∫ z in S, f i z
  have hsum : Tendsto (fun m ↦ ∑ i, ∫ z in K i m, f i z) atTop (𝓝 E) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hlim i
  obtain ⟨m, hm⟩ := (hsum.eventually (lt_mem_nhds (show E - ε < E by linarith))).exists
  let C := fun i ↦ K i m
  have hread : Tendsto (fun n ↦ ∑ i, ∫ z in C i, e n (z + (a i n, 0))) atTop
      (𝓝 (∑ i, ∫ z in C i, f i z)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ hlocal i (C i) (hK i m).1 (hK i m).2
  have hlt : E + Real.pi * (q : ℝ) - (∑ i, ∫ z in C i, f i z) < Real.pi * (q : ℝ) + ε := by
    change E - ε < ∑ i, ∫ z in C i, f i z at hm
    linarith
  refine ⟨C, fun i ↦ hK i m, ?_⟩
  filter_upwards [eventually_outside_eq a hsep (C := C) (fun i ↦ (hK i m).1)
    (fun i ↦ (hK i m).2.trans sdiff_subset) he,
    (htotal.sub hread).eventually (gt_mem_nhds hlt)] with n heq hn
  rw [heq]
  exact hn

/-- **Low-index tightness.** Let the total energy tend to the sum of the
level energies plus π times an even integer at most one. If the centres
separate and the translated integrals converge on compact sets away from
each level's finite exceptional set, arbitrarily little energy remains
outside a fixed family of translated compact sets.

Use `I = Set.Ioo 0 1` or `I = Set.Icc 0 1` for the native strips. The upper
bound holds even for signed integrable functions. No extraction, assumed
tightness, or identification of any concentration point is used. -/
public theorem energy_tightness_of_even_defect (hq : Even q) (hb : q ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ι → Set Plane,
      (∀ i, IsCompact (C i) ∧ C i ⊆ {z : Plane | z.2 ∈ I} \ Z i) ∧
      ∀ᶠ n in atTop, (∫ z in {z : Plane | z.2 ∈ I} \
        ⋃ i, (fun w : Plane ↦ w + (a i n, 0)) '' C i, e n z) < ε := by
  intro ε hε
  have hq₀ : q ≤ 0 := by obtain ⟨k, hk⟩ := hq; omega
  have hπ : Real.pi * (q : ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by exact_mod_cast hq₀)
  obtain ⟨C, hc, h⟩ :=
    outside_lt_defect_add hI e f he hf a hsep Z hZ hlocal q htotal ε hε
  exact ⟨C, hc, h.mono fun _ hn ↦ hn.trans_le (add_le_of_nonpos_left hπ)⟩

/-- For nonnegative source energy, the same hypotheses force equality
of the source index and the sum of the fixed-parameter level indices.
In particular the total integral converges to the full level sum. -/
public theorem even_energy_defect_eq_zero (hq : Even q) (hb : q ≤ 1)
    (hnonneg : ∀ n, 0 ≤ᵐ[volume.restrict {z : Plane | z.2 ∈ I}] e n) : q = 0 := by
  have hq₀ : q ≤ 0 := by obtain ⟨k, hk⟩ := hq; omega
  by_contra hne
  have hneg : Real.pi * (q : ℝ) < 0 :=
    mul_neg_of_pos_of_neg Real.pi_pos (by exact_mod_cast lt_of_le_of_ne hq₀ hne)
  obtain ⟨C, _, h⟩ := outside_lt_defect_add hI e f he hf a hsep Z hZ hlocal q htotal
    _ (neg_pos.mpr hneg)
  obtain ⟨n, hn⟩ := h.exists
  rw [add_neg_cancel] at hn
  exact hn.not_ge (setIntegral_nonneg_of_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset sdiff_subset (hnonneg n)))

end

end JainFirst.Floer

module

public import JainFirst.Floer.V4.PairExistence.ChordDecayTransport
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Uniform and exponential end jets under centered chart changes

The fixed-boundary bootstrap uses rate zero to derive a uniform second
jet before deriving positive first-jet decay. Both that uniform estimate
and every positive rate are preserved by true chart transitions.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace JainFirst.Pairwise

open Floer Floer.V4

variable {E H M V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "Iᵥ" => 𝓘(ℝ, V)
local notation "I𝓌" => 𝓘(ℝ, W)
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

omit [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
/-- Within-jet estimates through one order transfer from either centered
chart to the other with the same exponential rate. -/
theorem exists_cobordismFixedBoundary_centeredEndChartJets
    {ψ : PartialDiffeomorph I Iᵥ M V ∞} {χ : PartialDiffeomorph I I𝓌 M W ∞}
    {x : M} (hxψ : x ∈ ψ.source) (hxχ : x ∈ χ.source) (hψ : ψ x = 0) (hχ : χ x = 0)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u S)
    (out : Bool) (hlim : Tendsto u ((F out) ×ˢ 𝓟 T) (𝓝 x))
    {rate : ℝ} (hrate : 0 ≤ rate) {K : Set ℝ} (hK : K ⊆ T) (k : ℕ)
    (hjets : ∀ i ≤ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ K,
      ‖iteratedFDerivWithin ℝ i (ψ ∘ u) S (s, t)‖ ≤ C * Real.exp (-rate * |s|)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ K,
      ‖iteratedFDerivWithin ℝ k (χ ∘ u) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  let O := ψ.target ∩ ψ.symm ⁻¹' χ.source
  have hO : IsOpen O := ψ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage
    ψ.open_target χ.open_source
  have hO₀ : (0 : V) ∈ O := by
    rw [← hψ]
    refine ⟨ψ.map_source hxψ, ?_⟩
    change ψ.symm (ψ x) ∈ χ.source
    rw [show ψ.symm (ψ x) = x from ψ.left_inv hxψ]
    exact hxχ
  have hcomp : ContDiffOn ℝ ∞ (χ ∘ ψ.symm) O :=
    contMDiffOn_iff_contDiffOn.1
      (χ.contMDiffOn.comp (ψ.symm.contMDiffOn.mono inter_subset_left) inter_subset_right)
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hO₀)
  let K₀ := closedBall (0 : V) (r / 2)
  have hK₀ : K₀ ⊆ O := (closedBall_subset_ball (half_lt_self hr)).trans hrO
  obtain ⟨ρ, hρ, _, hρone, _, hρO⟩ :=
    (isCompact_closedBall (0 : V) (r / 2)).exists_contDiff_cutoff_eventuallyEq_one hO hK₀
  let g (w : V) := ρ w • χ (ψ.symm w)
  have hg : ContDiff ℝ ∞ g := hcomp.contDiff_smul_of_tsupport_subset hO hρ.contDiffOn hρO
  have hg₀ : g 0 = 0 := by
    change ρ 0 • χ (ψ.symm 0) = 0
    rw [← hψ, show ψ.symm (ψ x) = x from ψ.left_inv hxψ, hχ, smul_zero]
  let G (p : ℝ × V) := g p.2
  have hG : ContDiff ℝ ∞ G := hg.comp contDiff_snd
  let U := ψ.source ∩ ψ ⁻¹' ball (0 : V) (r / 2)
  have hU : IsOpen U := ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball
  have hxU : x ∈ U := ⟨hxψ, hψ ▸ mem_ball_self (half_pos hr)⟩
  let Tail : ℝ → Set ℝ := fun a ↦ if out then Iic a else Ici a
  have hnear : ∃ a : ℝ, ∀ s ∈ Tail a, ∀ t ∈ T, u (s, t) ∈ U := by
    have h := eventually_prod_principal_iff.mp (hlim.eventually (hU.mem_nhds hxU))
    cases out
    · exact eventually_atTop.1 h
    · exact eventually_atBot.1 h
  obtain ⟨a, ha⟩ := hnear
  let Q := Tail a ×ˢ T
  have hQ : UniqueDiffOn ℝ Q := by
    cases out
    · exact (uniqueDiffOn_Ici a).prod (uniqueDiffOn_Icc zero_lt_one)
    · exact (uniqueDiffOn_Iic a).prod (uniqueDiffOn_Icc zero_lt_one)
  let w := ψ ∘ u
  have hsrc : MapsTo u Q ψ.source := fun z hz ↦ (ha z.1 hz.1 z.2 hz.2).1
  have hval : MapsTo w Q K₀ := fun z hz ↦ ball_subset_closedBall (ha z.1 hz.1 z.2 hz.2).2
  have hw : ContDiffOn ℝ ∞ w Q :=
    contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp (hu.mono (fun _ hz ↦ ⟨mem_univ _, hz.2⟩)) hsrc)
  have hC (i : Fin (k + 1)) := hjets i (Nat.le_of_lt_succ i.isLt)
  choose C hC hC' using hC
  let D := 1 + ∑ i : Fin (k + 1), C i
  have hD : 1 ≤ D := by
    dsimp only [D]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hC i)
  have hDC (i : Fin (k + 1)) : C i ≤ D := by
    have h := Finset.single_le_sum (f := C) (fun i _ ↦ hC i) (Finset.mem_univ i)
    dsimp only [D]
    linarith
  have hAll : ∀ᶠ s : ℝ in F out, ∀ i : Fin (k + 1), ∀ t ∈ K,
      ‖iteratedFDerivWithin ℝ i w S (s, t)‖ ≤ D * Real.exp (-rate * |s|) := by
    have h := ((Set.toFinite (univ : Set (Fin (k + 1)))).eventually_all).2 fun i _ ↦ hC' i
    filter_upwards [h] with s hs i t ht
    exact (hs i (mem_univ _) t ht).trans (mul_le_mul_of_nonneg_right (hDC i) (Real.exp_nonneg _))
  have htail : ∀ᶠ s : ℝ in F out, Tail a ∈ 𝓝 s := by
    cases out
    · exact (eventually_gt_atTop a).mono fun _ hs ↦ Ici_mem_nhds hs
    · exact (eventually_lt_atBot a).mono fun _ hs ↦ Iic_mem_nhds hs
  obtain ⟨B, hB, hest⟩ := exists_scaled_coordinate_iteratedFDerivWithin_le hQ hG
    (K := ({0} : Set ℝ)) isCompact_singleton k D
  refine ⟨B, hB, ?_⟩
  filter_upwards [hAll, htail] with s hs htail t ht
  let z := (s, t)
  let a := Real.exp (-rate * |s|)
  have ha₀ : 0 < a := Real.exp_pos _
  have ha₁ : a ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate) (abs_nonneg _))
  have hz : z ∈ Q := ⟨mem_of_mem_nhds htail, hK ht⟩
  have hsQ : Q =ᶠ[𝓝 z] S := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds htail] with y hy
    exact ⟨fun h ↦ ⟨mem_univ _, h.2⟩, fun h ↦ ⟨hy, h.2⟩⟩
  have hb := hest (u := w) (t := fun _ ↦ 0) hw contDiffOn_const hz (mem_singleton 0) ha₀ ha₁
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_congr_set hsQ]
      exact hs ⟨i, Nat.lt_succ_of_le hi⟩ t ht)
    (fun i hi ↦ by
      rw [show (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = 0 from rfl, iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
      exact zero_le_one.trans hD)
  have hg' : (fun p ↦ G (0, w p) - G (0, 0)) = g ∘ w := by
    funext p
    simp only [G, hg₀, sub_zero, comp_apply]
  rw [hg'] at hb
  have hwz : ContinuousWithinAt w Q z := hw.continuousOn z hz
  have hEq : (χ ∘ u) =ᶠ[𝓝[Q] z] g ∘ w := by
    filter_upwards [self_mem_nhdsWithin, hwz.tendsto.eventually (hρone _ (hval hz))] with p hp hρp
    change χ (u p) = ρ (ψ (u p)) • χ (ψ.symm (ψ (u p)))
    change ρ (ψ (u p)) = 1 at hρp
    rw [hρp, one_smul, show ψ.symm (ψ (u p)) = u p from ψ.left_inv (hsrc hp)]
  rw [← iteratedFDerivWithin_congr_set hsQ, hEq.iteratedFDerivWithin_eq (hEq.eq_of_nhdsWithin hz)]
  exact hb

end JainFirst.Pairwise

module

public import JainFirst.Native.StripAnalysis.DecayingMembership
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeResidual

/-!
# Compactly supported smooth jets (package X5, auxiliary)

* `memLp_stripJet_of_hasCompactSupport`, `mem_stripW1p_of_hasCompactSupport`: a smooth compactly
  supported field with the trace conditions is a literal element of the weighted completion;
* `exists_interior_bump`: an interior bump with a prescribed value (zero traces);
* `topologicalClosure_span_stripCore_preimage`: the smooth compactly supported core has dense span in the
  completion (read inside the completion);
* `stripJet_eq_smul_pointJet`: at interior points the raw jet is the weighted pointwise jet.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.CylindricalRegularity.Conjugacy

open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem uniqueDiffOn_closedStrip : UniqueDiffOn ℝ Floer.closedStrip := by
  have he : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext fun z ↦ by simp
  rw [he]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

theorem closedStrip_mem_nhds {z : Point} (hz : z ∈ Floer.openStrip) : Floer.closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    fun _ hw ↦ Ioo_subset_Icc_self hw

/-- At interior points the raw jet is the weighted pointwise jet. -/
theorem stripJet_eq_smul_pointJet (δ : ℝ) (ξ : Point → V) {z : Point} (hz : z ∈ Floer.openStrip) :
    stripJet δ ξ z = Real.exp (δ * |z.1|) • pointJet ξ z := by
  simp only [stripJet, pointJet, fderivWithin_of_mem_nhds (closedStrip_mem_nhds hz)]

theorem memLp_stripJet_of_hasCompactSupport (δ : ℝ) {ξ : Point → V}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (hc : HasCompactSupport ξ) (p : ℝ≥0∞) :
    MemLp (stripJet δ ξ) p μ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  apply memLp_stripJet_of_exp_decay (rate := δ + 1) (C := 0) (R := |R| + 1) (by linarith) ξ
    (hξ.of_le (by simp))
  intro z hz hzR
  have hzt : z ∉ tsupport ξ := by
    intro h
    have h1 := hR h
    rw [mem_closedBall, dist_zero_right] at h1
    have h2 : |z.1| ≤ ‖z‖ := by
      rw [Prod.norm_def]
      exact (Real.norm_eq_abs z.1 ▸ le_max_left _ _)
    linarith [le_abs_self R]
  have hloc : ξ =ᶠ[𝓝 z] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 hzt
  have hd : fderivWithin ℝ ξ Floer.closedStrip z = 0 := by
    rw [(hloc.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hloc.self_of_nhds]
    exact fderivWithin_const_apply _
  rw [hd, hloc.self_of_nhds]
  simp

theorem mem_stripW1p_of_hasCompactSupport (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    {ξ : Point → V} (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (hc : HasCompactSupport ξ)
    (hplanes : ∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s) :
    ∃ v : StripW1p δ planes 4, (v.val : Point → V × V × V) =ᵐ[μ] stripJet δ ξ ∧
      v.val ∈ stripCore δ planes 4 := by
  have hLp := memLp_stripJet_of_hasCompactSupport δ hξ hc 4
  refine ⟨⟨hLp.toLp (stripJet δ ξ), mem_stripW1p_of_smooth δ planes 4 (by simp) ξ hξ hplanes hLp⟩,
    hLp.coeFn_toLp, ξ, hξ, hc, hplanes, hLp.coeFn_toLp⟩

/-- An interior bump with prescribed value and zero traces. -/
theorem exists_interior_bump {z : Point} (hz : z ∈ Floer.openStrip) (e : V) :
    ∃ ξ : Point → V, ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧ HasCompactSupport ξ ∧
      (∀ s, ξ (s, 0) = 0 ∧ ξ (s, 1) = 0) ∧ ξ z = e := by
  have hz' : z.2 ∈ Ioo (0 : ℝ) 1 := hz
  set ρ : ℝ := min z.2 (1 - z.2) with hρ
  have hρpos : 0 < ρ := lt_min hz'.1 (by linarith [hz'.2])
  let f : ContDiffBump z := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  refine ⟨fun w ↦ f w • e, (f.contDiff.smul contDiff_const).contDiffOn,
    f.hasCompactSupport.smul_right, fun s ↦ ⟨?_, ?_⟩, ?_⟩
  · have h : f (s, 0) = 0 := by
      apply f.zero_of_le_dist
      change ρ ≤ dist (s, (0 : ℝ)) z
      rw [Prod.dist_eq]
      refine le_trans ?_ (le_max_right _ _)
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hz'.1]
      exact min_le_left _ _
    simp [h]
  · have h : f (s, 1) = 0 := by
      apply f.zero_of_le_dist
      change ρ ≤ dist (s, (1 : ℝ)) z
      rw [Prod.dist_eq]
      refine le_trans ?_ (le_max_right _ _)
      rw [Real.dist_eq, abs_of_pos (by linarith [hz'.2])]
      exact min_le_right _ _
    simp [h]
  · have h : f z = 1 := f.one_of_mem_closedBall (mem_closedBall_self (by positivity))
    simp [h]

/-- The span of the smooth compactly supported core is dense **inside** the completion. -/
theorem topologicalClosure_span_stripCore_preimage (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (Submodule.span ℝ {k : StripW1p δ planes p | k.val ∈ stripCore δ planes p}).topologicalClosure
      = ⊤ := by
  set S := StripW1p δ planes p
  set K : Set S := {k : S | k.val ∈ stripCore δ planes p}
  have himage : (S.subtype : S → Lp (V × V × V) p μ) '' (Submodule.span ℝ K : Set S) =
      (Submodule.span ℝ (stripCore δ planes p) : Set (Lp (V × V × V) p μ)) := by
    have h := Submodule.map_span S.subtype K
    have hK : (S.subtype : S → Lp (V × V × V) p μ) '' K = stripCore δ planes p := by
      ext x
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact hk
      · intro hx
        exact ⟨⟨x, Submodule.le_topologicalClosure _ (Submodule.subset_span hx)⟩, hx, rfl⟩
    rw [hK] at h
    rw [← h]
    rfl
  apply eq_top_iff.2
  intro x _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change x.val ∈ closure ((S.subtype : S → Lp (V × V × V) p μ) '' (Submodule.span ℝ K : Set S))
  rw [himage, ← Submodule.topologicalClosure_coe]
  exact x.property

end JainFirst.Unconditional.CylindricalRegularity.Conjugacy

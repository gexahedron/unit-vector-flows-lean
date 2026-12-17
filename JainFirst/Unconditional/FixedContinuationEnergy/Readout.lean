module

public import JainFirst.Unconditional.FixedContinuationEnergy.Stretch

/-! A smooth square made from a strip with its two complete asymptotic
paths. Only the difference from each path is extended by zero. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

variable {M V : Type} [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "θ" => Real.smoothTransition

def extended (u : C(Square,M)) (z : Point) : M :=
  u (lengthAt z.1, chordParameter (θ z.2))

def difference (ι : M → V) (u : C(Square,M)) (g : C(ChordInterval,M)) (z : Point) : V :=
  ι (stripMap u z) - ι (g (chordParameter z.2))

theorem theta_mem (t : ℝ) : θ t ∈ Width :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem extended_left (ι : M → V) (u : C(Square,M)) (g : C(ChordInterval,M))
    (h : ∀ t, u (chordStart,t) = g t) (z : Point) (hz : z.1 < 1/2) :
    ι (extended u z) = ι (g (chordParameter (θ z.2))) +
      tailJet (-1) θ (difference ι u g) 0 (nearEnd z.1,z.2) := by
  by_cases hp : 0 < z.1
  · have hh : z.1 ∈ Ioo (0:ℝ) 1 := ⟨hp,by linarith⟩
    simp only [extended, lengthAt_middle hh, tailJet, ite_eq_left ((nearEnd_pos hz).mpr hp),
      pow_zero,one_smul,difference,stripMap,neg_one_mul,nearEnd_eq hz hp,add_sub_cancel]
  simp only [extended,lengthAt_left (le_of_not_gt hp),h,tailJet,nearEnd_pos hz,
    ite_eq_right hp,add_zero]

theorem extended_right (ι : M → V) (u : C(Square,M)) (g : C(ChordInterval,M))
    (h : ∀ t, u (chordFinish,t) = g t) (z : Point) (hz : 1/2 < z.1) :
    ι (extended u z) = ι (g (chordParameter (θ z.2))) +
      tailJet 1 θ (difference ι u g) 0 (nearEnd (1-z.1),z.2) := by
  have hh : 1-z.1 < 1/2 := by linarith
  by_cases hp : z.1 < 1
  · have hs : z.1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,hp⟩
    simp only [extended, lengthAt_middle hs, tailJet,
      ite_eq_left ((nearEnd_pos hh).mpr (sub_pos.mpr hp)), pow_zero,one_smul,difference,stripMap,
      one_mul,nearEnd_eq' hz hp,add_sub_cancel]
  have hnp : ¬ 0 < 1-z.1 := by linarith
  simp only [extended,lengthAt_right (le_of_not_gt hp),h,tailJet,nearEnd_pos hh,
    ite_eq_right hnp,add_zero]

theorem extended_readout (ι : M → V) (u : C(Square,M))
    (g₀ g₁ : C(ChordInterval,M))
    (h₀ : ∀ t, u (chordStart,t) = g₀ t) (h₁ : ∀ t, u (chordFinish,t) = g₁ t)
    (hg₀ : ContDiffOn ℝ ∞ (fun t ↦ ι (g₀ (chordParameter t))) Width)
    (hg₁ : ContDiffOn ℝ ∞ (fun t ↦ ι (g₁ (chordParameter t))) Width)
    (h : ContDiffOn ℝ ∞ (ι ∘ stripMap u) S)
    (hm : Rapid (-1) (difference ι u g₀)) (hp : Rapid 1 (difference ι u g₁)) :
    ContDiff ℝ ∞ (ι ∘ extended u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  rcases lt_trichotomy z.1 (1/2) with hz | hz | hz
  · have ha : ContDiff ℝ ∞ (fun p : Point ↦ ι (g₀ (chordParameter (θ p.2)))) :=
      hg₀.comp_contDiff (Real.smoothTransition.contDiff.comp contDiff_snd) fun p ↦ theta_mem _
    have hb : ContDiffAt ℝ ∞ (fun p : Point ↦ (nearEnd p.1,p.2)) z :=
      ((nearEnd_smooth hz).comp z contDiffAt_fst).prodMk contDiffAt_snd
    apply (ha.contDiffAt.add ((contDiff_tailJet Real.smoothTransition.contDiff theta_mem hm 0
      ).contDiffAt.comp z hb)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hz)] with p hq
    exact extended_left ι u g₀ h₀ p hq
  · have hmz : z.1 ∈ Ioo (0:ℝ) 1 := by rw [hz]; norm_num
    have hc : ContDiffOn ℝ ∞ (fun p : Point ↦ (stretch p.1,θ p.2))
        {p | p.1 ∈ Ioo (0:ℝ) 1} :=
      fun p ph ↦ (((stretch_smooth ph).comp p contDiffAt_fst).prodMk
        (Real.smoothTransition.contDiff.comp contDiff_snd).contDiffAt).contDiffWithinAt
    have hn : {p : Point | p.1 ∈ Ioo (0:ℝ) 1} ∈ 𝓝 z :=
      continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmz)
    apply ((h.comp hc (fun p _ ↦ theta_mem _)).contDiffAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with p ph
    simp [extended,stripMap,lengthAt_middle (show p.1 ∈ Ioo (0:ℝ) 1 from ph)]
  · have ha : ContDiff ℝ ∞ (fun p : Point ↦ ι (g₁ (chordParameter (θ p.2)))) :=
      hg₁.comp_contDiff (Real.smoothTransition.contDiff.comp contDiff_snd) fun p ↦ theta_mem _
    have hb : ContDiffAt ℝ ∞ (fun p : Point ↦ (nearEnd (1-p.1),p.2)) z :=
      ((nearEnd_smooth (x := 1-z.1) (by linarith)).comp z
        (contDiffAt_const.sub contDiffAt_fst)).prodMk contDiffAt_snd
    apply (ha.contDiffAt.add ((contDiff_tailJet Real.smoothTransition.contDiff theta_mem hp 0
      ).contDiffAt.comp z hb)).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hz)] with p hq
    exact extended_right ι u g₁ h₁ p hq

end JainFirst.Unconditional.FixedContinuationEnergy

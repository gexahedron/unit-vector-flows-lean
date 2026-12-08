module
public import JainFirst.Unconditional.ContinuationActualIndex.RelativeWidthFeatureProductJet

/-! Holonomic frozen width jets are independent of the longitudinal
coordinate, including the actual one-sided jets at the strip edges. -/

@[expose] public noncomputable section

open Filter Set Function
open scoped Topology ContDiff

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1150000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Turn the exact full-width relative C¹ bound into a continuous
transverse frozen jet at exactly the same original rate. -/
theorem relativeWidthJetBound_to_transverseFeatureJet
    {l : Filter ℝ} {ρ : ℝ → ℝ} (χ : Point → X) (a : ℝ → X)
    (ha : ContDiffOn ℝ ∞ (a ∘ Prod.snd) closedStrip)
    (h : RelativeWidthJetBound l ρ χ (a ∘ Prod.snd)) :
    let β (t : ℝ) := (a t,fderivWithin ℝ (a ∘ Prod.snd) closedStrip (0,t))
    ContinuousOn β Width ∧
    ∃ C ≥ (0 : ℝ), ∀ᶠ s in l, ∀ t ∈ Width,
      ‖(χ (s,t),fderivWithin ℝ χ closedStrip (s,t)) - β t‖ ≤ C*ρ s := by
  let v : Point → X := a ∘ Prod.snd
  let b (t : ℝ) : Point := (0,t)
  let β (t : ℝ) := (a t,fderivWithin ℝ v closedStrip (b t))
  have hUnique : UniqueDiffOn ℝ closedStrip := by
    have hS : closedStrip = (univ : Set ℝ) ×ˢ Width := Set.ext fun z ↦ by simp
    rw [hS]
    exact UniqueDiffOn.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)) uniqueDiffOn_Icc_zero_one
  have hb : ContDiff ℝ ∞ b := contDiff_const.prodMk contDiff_id
  have hbS : MapsTo b Width closedStrip := fun _ ht ↦ ht
  have ha' : ContDiffOn ℝ ∞ a Width := ha.comp hb.contDiffOn hbS
  refine ⟨ha'.continuousOn.prodMk
    ((ha.continuousOn_fderivWithin hUnique (by simp)).comp hb.continuous.continuousOn hbS),?_⟩
  obtain ⟨C,hC,hCtail⟩ := h
  refine ⟨C,hC,hCtail.mono ?_⟩
  intro s hs t ht
  have hJet (s₀ : ℝ) : fderivWithin ℝ v closedStrip (s₀,t) =
      (fderivWithin ℝ a Width t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    let z : Point := (s₀,t)
    have hS : HasFDerivWithinAt (Prod.snd : Point → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
        closedStrip z := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).hasFDerivWithinAt
    have hM : MapsTo (Prod.snd : Point → ℝ) closedStrip Width := fun _ hz ↦ hz
    have hT : HasFDerivWithinAt a (fderivWithin ℝ a Width t) Width (Prod.snd z) :=
      (ha'.differentiableOn (by simp) t ht).hasFDerivWithinAt
    exact (hT.comp z hS hM).fderivWithin (hUnique z ht)
  have he : fderivWithin ℝ v closedStrip (s,t) = fderivWithin ℝ v closedStrip (0,t) :=
    (hJet s).trans (hJet 0).symm
  have h0 := hs t ht
  change ‖χ (s,t)-a t‖ + ‖fderivWithin ℝ χ closedStrip (s,t)-fderivWithin ℝ v closedStrip (s,t)‖ ≤ _ at h0
  rw [he] at h0
  change max ‖χ (s,t)-a t‖ ‖fderivWithin ℝ χ closedStrip (s,t)-fderivWithin ℝ v closedStrip (0,t)‖ ≤ _
  exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))).trans h0

/-- On the original open strip, this very same closed-width transverse
jet is the literal usual time derivative. In particular, this is the
natural input of the frozen Hamiltonian variational cancellation. -/
theorem actualTransverseWithinJet_eq_timeDerivative (a : ℝ → X)
    (ha : ContDiffOn ℝ ∞ (a ∘ Prod.snd) closedStrip)
    (s t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    fderivWithin ℝ (a ∘ Prod.snd) closedStrip (s,t) =
      (fderiv ℝ a t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  let b (x : ℝ) : Point := (0,x)
  have hb : ContDiff ℝ ∞ b := contDiff_const.prodMk contDiff_id
  have hbS : MapsTo b Width closedStrip := fun _ hx ↦ hx
  have ha₀ : ContDiffOn ℝ ∞ a Width := ha.comp hb.contDiffOn hbS
  have ht₀ : t ∈ Width := Ioo_subset_Icc_self ht
  have htd : DifferentiableAt ℝ a t :=
    (ha₀.differentiableOn (by simp) t ht₀).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hz : closedStrip ∈ 𝓝 (s,t) :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds ht)
      (fun _ hx ↦ Ioo_subset_Icc_self hx)
  rw [fderivWithin_of_mem_nhds hz]
  exact (htd.hasFDerivAt.comp (s,t) hasFDerivAt_snd).fderiv

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.actualTransverseWithinJet_eq_timeDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualTransverseWithinJet_eq_timeDerivative

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.relativeWidthJetBound_to_transverseFeatureJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms relativeWidthJetBound_to_transverseFeatureJet

end JainFirst.Unconditional.ContinuationActualIndex

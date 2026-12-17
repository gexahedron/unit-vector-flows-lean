module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFullChordJet
public import Mathlib.Analysis.Normed.Operator.Prod
import all JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Floer.StripDomain

/-! Exact bounded linear finite assembly of full chord jets, used to
combine the two spherical trace factors, the remaining sphere product,
and the constant planar block of the selected moving continuation. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem FullChordJet.linearMap {f a : Point → V} {l : Filter ℝ} {μ : ℝ → ℝ}
    (h : FullChordJet f a l μ) (L : V →L[ℝ] W)
    (hf : DifferentiableOn ℝ f Floer.closedStrip) (ha : DifferentiableOn ℝ a Floer.closedStrip)
    (hμ : ∀ s, 0 ≤ μ s) :
    FullChordJet (L ∘ f) (L ∘ a) l μ := by
  obtain ⟨C,hC,hT⟩ := h
  refine ⟨(1 + ‖L‖) * C, by positivity, ?_⟩
  filter_upwards [hT] with s hT t ht
  let z : Point := (s,t)
  have hz : z ∈ Floer.closedStrip := ht
  have hdf := (L.hasFDerivAt.comp_hasFDerivWithinAt z (hf z hz).hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedStrip z hz)
  have hda := (L.hasFDerivAt.comp_hasFDerivWithinAt z (ha z hz).hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedStrip z hz)
  have he : L.comp (fderivWithin ℝ f Floer.closedStrip z) - L.comp (fderivWithin ℝ a Floer.closedStrip z) =
      L.comp (fderivWithin ℝ f Floer.closedStrip z - fderivWithin ℝ a Floer.closedStrip z) := by
    apply ContinuousLinearMap.ext
    intro v
    exact (L.map_sub _ _).symm
  change ‖L (f z) - L (a z)‖ + ‖fderivWithin ℝ (L ∘ f) Floer.closedStrip z -
    fderivWithin ℝ (L ∘ a) Floer.closedStrip z‖ ≤ (1 + ‖L‖) * C * μ s
  rw [← L.map_sub, hdf, hda, he]
  calc
    _ ≤ ‖L‖ * ‖f z - a z‖ +
      ‖L‖ * ‖fderivWithin ℝ f Floer.closedStrip z - fderivWithin ℝ a Floer.closedStrip z‖ :=
      add_le_add (L.le_opNorm _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = ‖L‖ * (‖f z - a z‖ +
      ‖fderivWithin ℝ f Floer.closedStrip z - fderivWithin ℝ a Floer.closedStrip z‖) := by ring
    _ ≤ ‖L‖ * (C * μ s) := mul_le_mul_of_nonneg_left (hT t ht) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC.le (hμ s))

variable {V₀ V₁ W₀ W₁ : Type}
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]

theorem FullChordJet.operatorProdMap
    {f a : Point → V₀ →L[ℝ] W₀} {g b : Point → V₁ →L[ℝ] W₁}
    {l : Filter ℝ} {μ : ℝ → ℝ}
    (h₀ : FullChordJet f a l μ) (h₁ : FullChordJet g b l μ)
    (hf : DifferentiableOn ℝ f Floer.closedStrip) (ha : DifferentiableOn ℝ a Floer.closedStrip)
    (hg : DifferentiableOn ℝ g Floer.closedStrip) (hb : DifferentiableOn ℝ b Floer.closedStrip)
    (hμ : ∀ s, 0 ≤ μ s) :
    FullChordJet (fun z ↦ (f z).prodMap (g z)) (fun z ↦ (a z).prodMap (b z)) l μ := by
  exact (h₀.prodMk h₁ hf ha hg hb).linearMap (ContinuousLinearMap.prodMapL ℝ V₀ W₀ V₁ W₁)
    (hf.prodMk hg) (ha.prodMk hb) hμ

end JainFirst.Pairwise.NativeSelectedContinuationFredholm

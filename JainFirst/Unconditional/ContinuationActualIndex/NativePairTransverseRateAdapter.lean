module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualNativeCoefficientPairRate
public import JainFirst.Unconditional.ContinuationActualIndex.ActualTransverseFeatureJet

/-! Isolate the exact rate adapter from the very large actual cylindrical
target models. It takes the literal original compact-feature error and
preserves its coefficient-pair carrier and within jet. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Analysis JainFirst.Floer
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E A X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Λ" => HilbertParameters

/-- Produce the exact live/frozen coefficient estimates without making
any claim about a new chart or derivative. The actual cylindrical
specialization supplies the literal chosen compact feature. -/
theorem nativeContinuationJetCoefficientPair_rate_of_transverseFeature
    (q : X × E → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point) (hc : ContDiff ℝ ∞ clock)
    {U : Set A} (hU : IsOpen U)
    (J : Point × A → A →L[ℝ] A) (H : (Λ × Point) × A → A)
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ U)) (hH : ContDiffOn ℝ ∞ H (univ ×ˢ U))
    (a : Λ) (χ : Point → X) (b : ℝ → X)
    (hb : ContDiffOn ℝ ∞ (b ∘ Prod.snd) closedStrip)
    (hDom : ∀ t ∈ Width, Injective (vertical q (b t,0)) ∧ q (b t,(0 : E)) ∈ U)
    {l : Filter ℝ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ l (𝓝 0))
    (h : RelativeWidthJetBound l ρ χ (b ∘ Prod.snd)) :
    let N (z : Point) := nativeContinuationJetCoefficientPair q clock J H
      (a,(χ z,fderivWithin ℝ χ closedStrip z),(0 : E))
    let M (t : ℝ) := nativeContinuationJetCoefficientPair q clock J H
      (a,(b t,fderivWithin ℝ (b ∘ Prod.snd) closedStrip (0,t)),(0 : E))
    ∃ B ≥ (0 : ℝ), ∀ᶠ s in l, ∀ t ∈ Width,
      ‖(N (s,t)).1-(M t).1‖ + ‖(N (s,t)).2-(M t).2‖ ≤ B*ρ s := by
  let β (t : ℝ) := (b t,fderivWithin ℝ (b ∘ Prod.snd) closedStrip (0,t))
  obtain ⟨hβ,C,hC,hTail⟩ := relativeWidthJetBound_to_transverseFeatureJet χ b hb h
  have hbD (t : ℝ) (ht : t ∈ Width) :
      (β t,(0 : E)) ∈ JainFirst.Pairwise.NativeSelectedContinuationSection.domain q U :=
    hDom t ht
  exact nativeContinuationJetCoefficientPair_actualTailRate q clock hq hc hU J H hJ hH
    a χ β hβ hbD hρ hC hTail

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.nativeContinuationJetCoefficientPair_rate_of_transverseFeature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeContinuationJetCoefficientPair_rate_of_transverseFeature

end JainFirst.Unconditional.ContinuationActualIndex

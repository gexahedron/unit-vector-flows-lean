module
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactEndTailRate

/-! The joint continuation coefficient pair has the original within first
jet rate. The potential is exactly the derivative in the last, physical
displacement slot of the same native map. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {E X A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

local notation "Point" => ℝ × ℝ
local notation "Jet" => X × (Point →L[ℝ] X)
local notation "B" => HilbertParameters × (Jet × E)
local notation "Endo" => E →L[ℝ] E
local notation "Width" => Icc (0 : ℝ) 1

/-- Exact native principal and the physical displacement-slot derivative. -/
def nativeContinuationJetCoefficientPair
    (q : X × E → A) (clock : X → Point)
    (J : Point × A → A →L[ℝ] A) (V : (HilbertParameters × Point) × A → A)
    (b : B) : Endo × Endo :=
  (principal q clock J b,
    (fderiv ℝ (zeroth q clock J V) b).comp
      ((ContinuousLinearMap.inr ℝ HilbertParameters (Jet × E)).comp
        (ContinuousLinearMap.inr ℝ Jet E)))

/-- The exact native coefficient pair keeps the signed rate on the original
closed width. It includes all source terms of the actual physical jet. -/
theorem nativeContinuationJetCoefficientPair_actualTailRate
    (q : X × E → A) (clock : X → Point)
    (hq : ContDiff ℝ ∞ q) (hCl : ContDiff ℝ ∞ clock)
    {U : Set A} (hU : IsOpen U)
    (J : Point × A → A →L[ℝ] A) (V : (HilbertParameters × Point) × A → A)
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ U)) (hV : ContDiffOn ℝ ∞ V (univ ×ˢ U))
    (a₀ : HilbertParameters) (χ : Point → X) (β : ℝ → Jet)
    (hβ : ContinuousOn β Width)
    (hEndDomain : ∀ t ∈ Width, (β t,(0 : E)) ∈ JainFirst.Pairwise.NativeSelectedContinuationSection.domain q U)
    {l : Filter ℝ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ l (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : ∀ᶠ s in l, ∀ t ∈ Width,
      ‖(χ (s,t), fderivWithin ℝ χ closedStrip (s,t)) - β t‖ ≤ C*ρ s) :
    ∃ C' ≥ (0 : ℝ), ∀ᶠ s in l, ∀ t ∈ Width,
      let p : B := (a₀,(χ (s,t), fderivWithin ℝ χ closedStrip (s,t)),(0 : E))
      let p' : B := (a₀,β t,(0 : E))
      ‖(nativeContinuationJetCoefficientPair q clock J V p).1 -
          (nativeContinuationJetCoefficientPair q clock J V p').1‖ +
      ‖(nativeContinuationJetCoefficientPair q clock J V p).2 -
          (nativeContinuationJetCoefficientPair q clock J V p').2‖ ≤ C'*ρ s := by
  let D : Set B := univ ×ˢ JainFirst.Pairwise.NativeSelectedContinuationSection.domain q U
  have hD : IsOpen D := isOpen_univ.prod (isOpen_domain q hq hU)
  obtain ⟨hP,hS⟩ := contDiffOn_coefficients q clock hq hCl hJ hV
  let F : B → Endo × Endo := nativeContinuationJetCoefficientPair q clock J V
  have hF : ContDiffOn ℝ ∞ F D :=
    hP.prodMk ((hS.fderiv_of_isOpen (m := ∞) hD (by simp)).clm_comp contDiffOn_const)
  let a (z : Point) : B := (a₀,(χ z, fderivWithin ℝ χ closedStrip z),(0 : E))
  let b (t : ℝ) : B := (a₀,β t,(0 : E))
  have hb : ContinuousOn b Width := continuousOn_const.prodMk (hβ.prodMk continuousOn_const)
  have hbK : IsCompact (b '' Width) := isCompact_Icc.image_of_continuousOn hb
  have hbD : b '' Width ⊆ D := by
    rintro p ⟨t,ht,rfl⟩
    exact ⟨mem_univ _,hEndDomain t ht⟩
  have hR : ∀ᶠ s in l, ∀ t ∈ Width, ‖a (s,t) - b t‖ ≤ C*ρ s := by
    filter_upwards [hTail] with s hs t ht
    change max ‖a₀-a₀‖
      (max ‖(χ (s,t),fderivWithin ℝ χ closedStrip (s,t))-β t‖ ‖(0 : E)-0‖) ≤ _
    simpa only [sub_self,norm_zero,max_eq_left (norm_nonneg _),max_eq_right (norm_nonneg _)]
      using hs t ht
  obtain ⟨A₀,hA₀,hOut⟩ := map_closedWidth_tail_rate_of_actualCompactEnd F hbK hD hbD hF
    a b (fun t ht ↦ mem_image_of_mem b ht) hρ hC hR
  refine ⟨A₀+A₀,add_nonneg hA₀ hA₀,?_⟩
  filter_upwards [hOut] with s hs t ht
  dsimp only
  have hg := hs t ht
  change ‖(F (a (s,t)) - F (b t)).1‖ + ‖(F (a (s,t)) - F (b t)).2‖ ≤ _
  exact (add_le_add ((norm_fst_le _).trans hg) ((norm_snd_le _).trans hg)).trans_eq (by ring)

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.nativeContinuationJetCoefficientPair_actualTailRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeContinuationJetCoefficientPair_actualTailRate

end JainFirst.Unconditional.ContinuationActualIndex

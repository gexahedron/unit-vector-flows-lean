module

public import JainFirst.Floer.V4.PairExistence.StripChordGraphTails
import all JainFirst.Floer.V4.PairExistence.StationaryStripCompactification

/-! A neighbourhood of a compact pair of opposite strip ends contains
the simultaneous shifted strip features across the growing neck. -/

public noncomputable section

open Filter Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

local notation "Sq" => (ChordInterval × ChordInterval)

/-- A fixed trim off both component cores keeps their joint features
in the actual common chart, including on arbitrarily long necks. -/
theorem exists_two_compactTails_mem_after_fixedTrim
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (L : C(Sq,X)) (R : C(Sq,Y)) {U : Set (X × Y × ℝ)} (hU : IsOpen U)
    (hEnd : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      (L (chordFinish,t),R (chordStart,t),β) ∈ U) :
    ∃ S ≥ (0 : ℝ), ∀ (ℓ s : ℝ) (t : ChordInterval) (β : ℝ),
      |s| ≤ ℓ-S → β ∈ Icc (0 : ℝ) 1 →
      (L (stripParameter (s+ℓ),t),R (stripParameter (s-ℓ),t),β) ∈ U := by
  let f (q : Sq × (ChordInterval × ℝ)) : X × Y × ℝ :=
    (L (q.1.1,q.2.1),R (q.1.2,q.2.1),q.2.2)
  have hf : Continuous f := (L.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
    ((R.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  have hK : IsCompact ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  have hSub : ({(chordFinish,chordStart)} : Set Sq) ×ˢ
      ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1) ⊆ f ⁻¹' U := by
    rintro ⟨q,t,β⟩ ⟨hq,ht⟩
    have hq' : q = (chordFinish,chordStart) := hq
    subst q
    exact hEnd t β ht.2
  obtain ⟨A,B,hA,_,hAend,hBt,hAB⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage hf) hSub
  obtain ⟨A₁,h₁,A₂,h₂,hAs⟩ := (mem_nhds_prod_iff).mp
    (hA.mem_nhds (hAend (mem_singleton (chordFinish,chordStart))))
  obtain ⟨a,ha⟩ := eventually_atTop.mp (stripParameter_tendsto_atTop.eventually h₁)
  obtain ⟨b,hb⟩ := eventually_atBot.mp (stripParameter_tendsto_atBot.eventually h₂)
  let S := max (max a (-b)) 0
  refine ⟨S,le_max_right _ _,fun ℓ s t β hs hβ ↦ ?_⟩
  have hs' := abs_le.mp hs
  have hS₁ : a ≤ S := (le_max_left a (-b)).trans (le_max_left _ _)
  have hS₂ : -b ≤ S := (le_max_right a (-b)).trans (le_max_left _ _)
  have h₁' : a ≤ s+ℓ := by linarith only [hs'.1,hS₁]
  have h₂' : s-ℓ ≤ b := by linarith only [hs'.2,hS₂]
  have hpair : (stripParameter (s+ℓ),stripParameter (s-ℓ)) ∈ A := hAs ⟨ha _ h₁',hb _ h₂'⟩
  have htβ : (t,β) ∈ B := hBt (show (t,β) ∈ (univ : Set ChordInterval) ×ˢ Icc 0 1 from ⟨mem_univ t,hβ⟩)
  exact hAB (show ((stripParameter (s+ℓ),stripParameter (s-ℓ)),t,β) ∈ A ×ˢ B from ⟨hpair,htβ⟩)

/-- In particular the overlap contains the whole middle half of each
sufficiently long physical splice. -/
theorem eventually_two_compactTails_mem_of_isOpen
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (L : C(Sq,X)) (R : C(Sq,Y)) {U : Set (X × Y × ℝ)} (hU : IsOpen U)
    (hEnd : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      (L (chordFinish,t),R (chordStart,t),β) ∈ U) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (s : ℝ) (t : ChordInterval) (β : ℝ),
      |s| ≤ ℓ/2 → β ∈ Icc (0 : ℝ) 1 →
      (L (stripParameter (s+ℓ),t),R (stripParameter (s-ℓ),t),β) ∈ U := by
  obtain ⟨S,_,hS⟩ := exists_two_compactTails_mem_after_fixedTrim L R hU hEnd
  filter_upwards [eventually_ge_atTop (2*S)] with ℓ hℓ s t β hs hβ
  exact hS ℓ s t β (by linarith only [hs,hℓ]) hβ

end JainFirst.Floer.V4

module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRaySelected
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootRayCompletion
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedAnchor
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryMaximalGap

/-! Literal fixed-brane root disc on the actual maximum. The real
outer ray is read in the original filled level; its marked endpoint
matches across the genuine unoccupied signed radial band. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem packed_boundary_child_signed_ray_on_actual_domain
    {D' : ContinuationData Ω} {p : R2} {S : Set ℂ} {m : ℂ → X} {Z : Finset ℂ}
    {σ : ℕ → ℕ} {c c₀ : ℕ → ℂ} {r ε : ℕ → ℝ}
    (T : FrozenPayloadOnChart D' p L₀ L₁ univ m S) (hS : S = HP)
    (hMap : NativePhysicalAffineMapReadback u σ c r m S Z) (top : Bool) (s : ℕ → ℝ)
    (hC : ∀ᶠ n in atTop,LInv (boundarySourceAffine top p (c₀ n))+(s n:ℂ) = c n)
    (hSign : ∀ᶠ n in atTop,(if top then -ε n else ε n) = r n) :
    Tendsto (fun t : ℝ ↦ m (t:ℂ)) atTop (𝓝 T.payload.attachmentValue) ∧
    ∀ t : ℝ, (t:ℂ) ∉ Z →
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (boundarySourceAffine top p (c₀ n+((ε n*t:ℝ):ℂ)))) atTop (𝓝 (m (t:ℂ))) := by
  subst S
  refine ⟨(packed_boundary_child_signed_ray_to_infinity T hMap top s hC hSign).1,?_⟩
  intro t ht
  have hm : (t:ℂ) ∈ HP \ (Z : Set ℂ) := ⟨(Complex.ofReal_im t).ge,ht⟩
  refine (hMap.values.tendsto_at hm).congr' ?_
  filter_upwards [hC,hSign] with n hn hs
  rw [selectedBubbleWindowMap_eq,signed_boundary_sample_window_original,hn,hs]
  simp only [nativeOriginalPhysicalAffineMap,StableExtraction.planeRescale,Complex.real_smul,Complex.ofReal_mul]

theorem compact_original_boundary_disc_root_match_of_empty_gap
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner : Fin N) (top : Bool) (hEdge : (oldActual.shapes.shape inner).edge = some top)
    (hDom : P.domain inner = HP)
    (hRoot : ¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {δ : ℝ} {Z : Finset R2} {v w : R2 → X}
    (hWin : NativeSelectedBubbleWindows u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) δ univ Z v)
    (hpZ : p (Q.root inner) ∈ Z)
    (hFilled : NativePunctureRemovalOutcome (D' (Q.root inner)) (fun _ ↦ L₀) (fun _ ↦ L₁) univ Z v w)
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono τ ∧ (∀ n,0 < ρ n) ∧
      Tendsto ρ atTop (𝓝 0) ∧
      let ε := actualPackedBoundaryWidth (P.scale inner) ∘ τ
      let s := a (level (Q.root inner)) ∘ R.select ∘ τ
      let c (n : ℕ) := compactSignedNeckCenter top (p (Q.root inner))
        (P.center inner (τ n) - (s n : ℂ))
      let A := boundarySourceAffine top (p (Q.root inner))
      RadialBelow ε ρ ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) s n
        (A (c n+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (w (p (Q.root inner))))) ∧
      (∃ child : ℝ → X, Tendsto child atTop (𝓝 (Q.terminal inner).payload.attachmentValue) ∧
        ∀ t > 0, Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) s n
          (A (c n+((ε n*t:ℝ):ℂ)))) atTop (𝓝 (child t))) ∧
      ((∀ d : ℕ → ℝ, (∀ᶠ n in atTop,d n ≠ 0) → RadialBelow ε d → RadialBelow d ρ →
        ∀ j, RadialBelow (nativeRadialDistance (fun i ↦ P.center i ∘ τ) inner j ε) d ∨
          RadialBelow d (nativeRadialDistance (fun i ↦ P.center i ∘ τ) inner j ε)) →
        (Q.terminal inner).payload.attachmentValue = w (p (Q.root inner))) := by
  let root := Q.root inner
  let P0 := p root
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  let c₀ := compactSignedNeckCenter top P0 ∘ c
  let ε := actualPackedBoundaryWidth (P.scale inner)
  let sh := oldActual.shapes.shape inner
  have hc : Tendsto c atTop (𝓝 (LInv P0)) := (oldActual.shapes.anchors.anchor inner).1
  obtain ⟨hp,hc₀,hReal,hε,hε₀,hCentre,hSign⟩ :=
    sh.signed_neck_anchor hEdge (oldActual.shapes.anchors.anchor inner)
  have hcS : ∀ᶠ n in atTop, c n ∈ complexStrip :=
    sh.eventually_local_center_in_strip s (P.scale_nonzero inner)
  have hx : w P0 ∈ (if top then L₁ else L₀) := by
    cases top
    · have he : (P0.1,(0 : ℝ)) = P0 := Prod.ext rfl hp.symm
      exact he ▸ hFilled.lower_trace P0.1
    · have he : (P0.1,(1 : ℝ)) = P0 := Prod.ext rfl hp.symm
      exact he ▸ hFilled.upper_trace P0.1
  obtain ⟨α,ρ,hα,_,hρ,hρ₀,_,_,_,_,_,hRat,_,hOut⟩ :=
    hWin.exists_filled_root_level_boundary_outer_neck_ray hFilled hpZ top hp hc hcS
      (fun _ : Unit ↦ ε) (fun _ ↦ hε₀)
  obtain ⟨hInf,hOff⟩ := packed_boundary_child_signed_ray_on_actual_domain
    (Q.terminal inner) hDom (oldActual.maps inner) top s hCentre (hSign.mono fun _ h ↦ h.2)
  let m n t := selectedBubbleWindowMap u P.subsequence s n
    (boundarySourceAffine top P0 (c₀ n+((ε n*t:ℝ):ℂ)))
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hα.tendsto_atTop.eventually hCentre)
  let ν (n : ℕ) := n+K
  have hν : StrictMono ν := fun _ _ h ↦ Nat.add_lt_add_right h _
  let ν' := α ∘ ν
  have hν' : StrictMono ν' := hα.comp hν
  obtain ⟨β,child,hβ,hIn,hChildEq⟩ := exists_complete_compact_chart_real_ray
    (isCompact_univ : IsCompact (univ : Set X)) (P.attachment inner)
    (fun n ↦ m (ν' n)) (fun t : ℝ ↦ P.map inner (t:ℂ))
    (fun _ _ ↦ mem_univ _) (fun t _ ht ↦ (hOff t ht).comp hν'.tendsto_atTop)
  let γ := ν ∘ β
  let τ := α ∘ γ
  have hγ : StrictMono γ := hν.comp hβ
  have hτ : StrictMono τ := hα.comp hγ
  have hT := hτ.tendsto_atTop
  have hRatio : RadialBelow (ε ∘ τ) (ρ ∘ γ) := by
    refine ((hRat ()).comp hγ.tendsto_atTop).congr fun n ↦ ?_
    change |ε (τ n)|/ρ (γ n) = ε (τ n)/ρ (γ n)
    rw [abs_of_pos (hε (τ n))]
  let Pτ := P.refineOriginal τ hτ
  let Qτ := Q.refineOriginal τ hτ
  let Rτ := R.refineOriginal τ hτ
  have hOuter : ∀ j, NativeAffineParent Pτ.center Pτ.scale Pτ.attachment inner j →
      ∃ δ > 0, ∀ᶠ n in atTop, δ*(ρ ∘ γ) n ≤ |Pτ.scale j n| := by
    intro j hj
    exact (hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj⟩).elim
  have hCentre' : Pτ.center inner = fun n ↦ (s (τ n):ℂ) +
      LInv (boundarySourceAffine top P0 (c₀ (τ n))) := by
    funext n
    have hh := hK (γ n) (Nat.le_add_left K (β n))
    exact hh.symm.trans (add_comm _ _)
  have hCI : Tendsto child atTop (𝓝 (Q.terminal inner).payload.attachmentValue) :=
    hInf.congr' hChildEq.symm
  have hOut' (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ τ) (s ∘ τ) n
        (boundarySourceAffine top P0 (c₀ (τ n)+((ρ (γ n)*t:ℝ):ℂ)))) atTop (𝓝 (w P0)) := by
    simpa only [selectedBubbleWindowMap_eq,Function.comp_def,τ,s,P0,root,c₀] using (hOut t ht).comp hγ.tendsto_atTop
  refine ⟨τ,ρ ∘ γ,hτ,fun n ↦ hρ (γ n),hρ₀.comp hγ.tendsto_atTop,hRatio,hOut',⟨child,hCI,hIn⟩,?_⟩
  intro hGap
  have hEq := compact_boundary_actual_maximal_empty_gap_marks_equal g Qτ Rτ hMax
    (oldActual.refineOriginal hτ) inner top hL hU hCut hNeg hPos hp
    (hT.eventually hData) (c := c₀ ∘ τ) (ε := ε ∘ τ) (ρ := ρ ∘ γ)
    (fun n ↦ hReal (τ n)) (hc₀.comp hT) (fun n ↦ hε (τ n)) (fun n ↦ hρ (γ n))
    (hε₀.comp hT) (hρ₀.comp hγ.tendsto_atTop) hRatio
    (hT.eventually (hSign.mono fun _ h ↦ h.1)) hCentre' hOuter hGap
    (hT.eventually hB) hx (parent := fun _ ↦ w P0) tendsto_const_nhds hCI
    (fun t ht ↦ hOut' t ⟨ht.1,ht.2.le⟩) hIn
  exact hEq.symm

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_boundary_child_signed_ray_on_actual_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_boundary_child_signed_ray_on_actual_domain

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_boundary_disc_root_match_of_empty_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_boundary_disc_root_match_of_empty_gap

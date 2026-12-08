module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryCleanGap
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryActualCleanMass
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEmptyGapRefine
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonGap

/-! No-neck on a true unoccupied compact signed boundary gap.
A mismatch supplies a strictly intermediate original probe. Its one
further original refinement avoids all old fixed cores, so actual
maximality makes its clean compact ring carry zero limiting mass. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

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

private theorem native_middle_ratio_of_outer_bound
    {d ρ r : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hSmall : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0))
    {γ : ℝ} (hγ : 0 < γ) (hW : ∀ᶠ n in atTop, γ*ρ n ≤ |r n|) :
    Tendsto (fun n ↦ d n/r n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hb : Tendsto (fun n ↦ (d n/ρ n)/γ) atTop (𝓝 0) := by
    simpa only [zero_div] using hSmall.div_const γ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
  filter_upwards [hW] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hd n)]
  calc
    d n/|r n| ≤ d n/(γ*ρ n) :=
      div_le_div_of_nonneg_left (hd n).le (mul_pos hγ (hρ n)) hn
    _ = (d n/ρ n)/γ := by rw [div_div,mul_comm (ρ n) γ]

/-- A fixed compact member's signed empty gap is discharged directly on
the actual maximum. The gap premise refers to the measured old centre
distances; no substitute label, chart, energy, or sequence is used. -/
theorem compact_boundary_actual_maximal_empty_gap_marks_equal
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hEdge : (p (Q.root inner)).2 = if top then 1 else 0)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hReal : ∀ n, (c n).im = 0)
    (hc : Tendsto c atTop (𝓝 0)) (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hWidth : ∀ᶠ n in atTop, ε n = |P.scale inner n|)
    (hCentre : P.center inner = fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) +
      LInv (boundarySourceAffine top (p (Q.root inner)) (c n)))
    (hOuter : ∀ j, NativeAffineParent P.center P.scale P.attachment inner j →
      ∃ γ > 0, ∀ᶠ n in atTop, γ*ρ n ≤ |P.scale j n|)
    (hActualGap : ∀ d : ℕ → ℝ, (∀ᶠ n in atTop, d n ≠ 0) →
      RadialBelow ε d → RadialBelow d ρ →
      ∀ j, RadialBelow (nativeRadialDistance P.center inner j ε) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j ε))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {x y : X} (hx : x ∈ (if top then L₁ else L₀)) {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    (hOut : ∀ t ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence
        (a (level (Q.root inner)) ∘ R.select) n (boundarySourceAffine top (p (Q.root inner))
          (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ A > 0, Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) n (boundarySourceAffine top (p (Q.root inner))
        (c n + ((ε n*A : ℝ) : ℂ)))) atTop (𝓝 (child A))) :
    x = y := by
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  have hBrane : CompactRemovalBraneAt (if top then L₁ else L₀) := by
    cases top
    · exact hL
    · exact hU
  apply compact_boundary_neck_marks_equal_of_original_clean_ring_mass u P.subsequence s (D' root)
    top hBrane hEdge hData hx hc hε hρ hε₀ hρ₀ hRatio hReal hParent hChild hOut hIn
  intro τ d hτ hd hD₀ hSmall hLarge
  let hτT := hτ.tendsto_atTop
  have hNZτ : ∀ j, ∀ᶠ n in atTop, P.scale j (τ n) ≠ 0 :=
    fun j ↦ hτT.eventually (P.scale_nonzero j)
  have hPairτ : ∀ j, inner ≠ j →
      BubbleChartPair (fun i ↦ P.center i ∘ τ) (fun i ↦ P.scale i ∘ τ) P.attachment inner j :=
    fun j hj ↦ (P.pair inner j hj).refine hτ
  have hInnerτ : Tendsto (fun n ↦ P.scale inner (τ n)/d n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine hSmall.congr' ?_
    filter_upwards [hτT.eventually hWidth] with n hn
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (hd n),← hn]
  have hAdτ : ∀ j, NativeAffineParent (fun i ↦ P.center i ∘ τ) (fun i ↦ P.scale i ∘ τ)
      P.attachment inner j → Tendsto (fun n ↦ d n/P.scale j (τ n)) atTop (𝓝 0) := by
    intro j hj
    obtain ⟨γ,hγ,hn⟩ := hOuter j
      (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hτ hj)
    exact native_middle_ratio_of_outer_bound hd (fun n ↦ hρ (τ n)) hLarge hγ (hτT.eventually hn)
  have hGapτ := native_radial_gap_exclusion_refine
    (fun j ↦ nativeRadialDistance P.center inner j ε) hε hρ hRatio hActualGap hτ
    (Eventually.of_forall fun n ↦ (hd n).ne') hSmall hLarge
  obtain ⟨κ,hκ,hTests⟩ := native_empty_gap_old_trim_avoidance_of_eventual_width
    (fun j ↦ P.center j ∘ τ) (fun j ↦ P.scale j ∘ τ) P.domain P.attachment inner hd hNZτ
    P.domain_closed hInnerτ hPairτ hAdτ hSmall hGapτ
  let ξ := τ ∘ κ
  have hξ : StrictMono ξ := hτ.comp hκ
  let hξT := hξ.tendsto_atTop
  let Qξ := Q.refineOriginal ξ hξ
  let Rξ := R.refineOriginal ξ hξ
  have hAdξ (j : Fin N) (q : ℂ) (hq : q ∈ P.attachment j)
      (hpq : Tendsto (fun n ↦ (P.center inner (ξ n)-P.center j (ξ n))/(P.scale j (ξ n) : ℂ))
        atTop (𝓝 q))
      (hs : Tendsto (fun n ↦ P.scale inner (ξ n)/P.scale j (ξ n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ d (κ n)/P.scale j (ξ n)) atTop (𝓝 0) := by
    have hP : NativeAffineParent (fun i ↦ P.center i ∘ ξ) (fun i ↦ P.scale i ∘ ξ)
        P.attachment inner j := ⟨q,hq,hpq,hs⟩
    obtain ⟨γ,hγ,hn⟩ := hOuter j
      (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hξ hP)
    exact native_middle_ratio_of_outer_bound (fun n ↦ hd (κ n)) (fun n ↦ hρ (ξ n))
      (hLarge.comp hκ.tendsto_atTop) hγ (hξT.eventually hn)
  have hF : (({0} : Finset ℂ) : Set ℂ) ⊆ HP := by
    intro z hz
    have he : z = 0 := by simpa only [Finset.coe_singleton,mem_singleton_iff] using hz
    subst z
    change 0 ≤ (0 : ℂ).im
    simp
  have hT : nativeBoundaryProbeRing ⊆ HP \ (({0} : Finset ℂ) : Set ℂ) := by
    simpa only [Finset.coe_singleton] using nativeBoundaryProbeRing_off_zero
  have h0 : (0 : ℂ) ∈ ({0} : Finset ℂ).map (compactBoundaryPhysicalOffsetEmbedding top) := by
    refine Finset.mem_map.2 ⟨0,by simp,?_⟩
    cases top <;> simp [compactBoundaryPhysicalOffsetEmbedding,compactBoundaryPhysicalOffset]
  refine ⟨κ,hκ,?_⟩
  apply compact_boundary_actual_clean_fixed_lens_mass_tendsto_zero
    g Qξ Rξ hMax (oldActual.refineOriginal hξ) inner top hL hU hCut hNeg hPos hEdge
    (hξT.eventually hData) (c := c ∘ ξ) (d := d ∘ κ) (fun n ↦ hReal (ξ n))
    (hc.comp hξT) (fun n ↦ hd (κ n)) (hD₀.comp hκ.tendsto_atTop)
    (by exact congrArg (fun c' ↦ c' ∘ ξ) hCentre) (hInnerτ.comp hκ.tendsto_atTop)
    hAdξ {0} hF ?_ (hξT.eventually hB) nativeBoundaryProbeRing_compact hT
  intro A hA hA0 m
  have hn : (0 : ℂ) ∉ A := fun hAin ↦ Set.disjoint_left.mp hA0 hAin h0
  exact hTests A hA hn m

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_actual_maximal_empty_gap_marks_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_actual_maximal_empty_gap_marks_equal

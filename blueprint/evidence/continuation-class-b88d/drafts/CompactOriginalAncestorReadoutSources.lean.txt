module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootOccupiedSignedData
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompactAncestorGaps
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestOldBandRoles
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalDiscFenceSources
import all JainFirst.StripCompactnessRescaling

/-! Retain the actual compact signed ancestor packet's physical
finite-fence sources and its proved middle-width ancestor rates. The
same chosen widths, original clean tests and gap rings are preserved;
no source-minimality statement is asserted for an arbitrary packet. -/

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
local notation "aff" => StableExtraction.planeRescale

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ δP : ℝ} {N₀ N nLevels : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

theorem exists_compact_packed_signed_clean_bands_with_sources_of_ancestor_bound
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) (top : Bool)
    (hEdge : (oldActual.shapes.shape inner).edge = some top)
    (hL : CompactRemovalBraneAt L₀) (hU : CompactRemovalBraneAt L₁)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {ρ : ℕ → ℝ} (hρ : ∀ n,0 < ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : RadialBelow (actualPackedBoundaryWidth (P.scale inner)) ρ)
    (hOuter : ∀ j, NativeAffineParent P.center P.scale P.attachment inner j →
      ∃ γ > 0, ∀ᶠ n in atTop, γ*ρ n ≤ |P.scale j n|)
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    let root := Q.root inner
    let s := a (level root) ∘ R.select
    let c (n : ℕ) := compactSignedNeckCenter top (p root) (P.center inner n-(s n:ℂ))
    ∃ (C : CompactOriginalSignedRootCleanBands P top (p root) s c
        (actualPackedBoundaryWidth (P.scale inner)) ρ)
      (points : SignedBoundaryNeckMiddleIndex C.m → Fin N → Option ℂ),
      (∀ i j, IntermediateLensOldChart (P.center inner ∘ C.select) (P.center j ∘ C.select)
        (C.width i.1) (P.scale j ∘ C.select) (P.attachment j) (points i j)) ∧
      (∀ i z,z ∈ C.F i ↔ z = 0 ∨
        ∃ j,points i j = some (compactBoundaryPhysicalOffset top z)) ∧
      (∀ (i : SignedBoundaryNeckMiddleIndex C.m) j q,q ∈ P.attachment j →
        Tendsto (fun n ↦ (P.center inner (C.select n)-P.center j (C.select n))/
          (P.scale j (C.select n):ℂ)) atTop (𝓝 q) →
        Tendsto (fun n ↦ P.scale inner (C.select n)/P.scale j (C.select n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ C.width i.1 n/P.scale j (C.select n)) atTop (𝓝 0)) := by
  classical
  dsimp only
  let root := Q.root inner
  let p₀ := p root
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := compactSignedNeckCenter top p₀ (P.center inner n-(s n:ℂ))
  let ε := actualPackedBoundaryWidth (P.scale inner)
  obtain ⟨hp,hc,hReal,hε,hε₀,hCentre,hSign⟩ :=
    (oldActual.shapes.shape inner).signed_neck_anchor hEdge (oldActual.shapes.anchors.anchor inner)
  obtain ⟨K,hK⟩ := eventually_atTop.1 hCentre
  let ν (n : ℕ) := n+K
  have hν : StrictMono ν := fun _ _ hab ↦ Nat.add_lt_add_right hab _
  obtain ⟨α,m,w,_,hα,_,hm,hw,hw₀,hwFirst,hwLast,_,hwRad,hGap⟩ :=
    exists_fin_ordered_literal_native_radial_widths (fun j ↦ P.center j ∘ ν) inner
      (fun n ↦ hε (ν n)) (fun n ↦ hρ (ν n)) (hε₀.comp hν.tendsto_atTop)
      (hρ₀.comp hν.tendsto_atTop) (hRatio.comp hν.tendsto_atTop) (P.strict.comp hν)
  let τ := ν ∘ α
  have hτ : StrictMono τ := hν.comp hα
  let Tτ := hτ.tendsto_atTop
  let P' := P.refineOriginal τ hτ
  let _ : Fintype (SignedBoundaryNeckMiddleIndex m) := Fintype.ofFinite _
  have hMajor {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (j : Fin N)
      (hj : NativeAffineParent (fun j ↦ P.center j ∘ ψ) (fun j ↦ P.scale j ∘ ψ) P.attachment inner j) :
      ∃ γ > 0, ∀ᶠ n in atTop, γ*ρ (ψ n) ≤ |P.scale j (ψ n)| := by
    obtain ⟨γ,hγ,hn⟩ := hOuter j
      (nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) hψ hj)
    exact ⟨γ,hγ,hψ.tendsto_atTop.eventually hn⟩
  have hwOuter (i : SignedBoundaryNeckMiddleIndex m) : RadialBelow (w i.1) (ρ ∘ τ) := by
    have he : w (Fin.last m) = ρ ∘ τ := by
      funext n
      exact congrFun hwLast n
    exact he ▸ hwRad _ _ (lt_of_le_of_ne (Fin.le_last _) i.2.2)
  have hAnc (i : SignedBoundaryNeckMiddleIndex m) (j : Fin N) (q : ℂ) (hq : q ∈ P.attachment j)
      (hPt : Tendsto (fun n ↦ (P'.center inner n-P'.center j n)/(P'.scale j n:ℂ)) atTop (𝓝 q))
      (hSc : Tendsto (fun n ↦ P'.scale inner n/P'.scale j n) atTop (𝓝 0)) :
      Tendsto (fun n ↦ w i.1 n/P'.scale j n) atTop (𝓝 0) := by
    obtain ⟨γ,hγ,hn⟩ := hMajor hτ j ⟨q,hq,hPt,hSc⟩
    exact signed_middle_width_ratio_of_outer_bound (hw _) (fun n ↦ hρ (τ n)) (hwOuter i) hγ hn
  have hFirst' : ∀ᶠ n in atTop,w 0 n = |P'.scale inner n| := by
    filter_upwards [Tτ.eventually hSign] with n hn
    rw [hwFirst]
    exact hn.1
  have hInner (i : SignedBoundaryNeckMiddleIndex m) :
      Tendsto (fun n ↦ P'.scale inner n/w i.1 n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have hh := hwRad (0 : Fin (m+1)) i.1 (Fin.pos_iff_ne_zero.2 i.2.1)
    refine hh.congr' ?_
    filter_upwards [hFirst'] with n hn
    change w 0 n/w i.1 n = |P'.scale inner n/w i.1 n|
    rw [abs_div,abs_of_pos (hw _ _),hn]
  have hOld (j : Fin N) : ∀ᶠ n in atTop,(P'.center j n).im ∈ Icc (0:ℝ) 1 := by
    filter_upwards [Tτ.eventually ((oldActual.shapes.shape j).eventually_local_center_in_strip
      (fun _ ↦ 0) (P.scale_nonzero j))] with n hn
    simpa [complexStrip,P',PhysicalAffinePacking.refineOriginal] using hn
  obtain ⟨κ,points,F,hκ,_,hSources,hFmem,hF,hTests⟩ :=
    exists_signed_boundary_common_native_clean_lenses_with_sources top
    P'.center P'.scale P'.domain P'.attachment inner (fun i : SignedBoundaryNeckMiddleIndex m ↦ w i.1)
    (Tτ.eventually ((oldActual.shapes.shape inner).literalEdge top hEdge)) hOld
    (fun i ↦ hw i.1) P'.scale_nonzero P'.domain_closed hInner (P'.pair inner) hAnc P'.strict
  let sel := τ ∘ κ
  have hSel : StrictMono sel := hτ.comp hκ
  let TSel := hSel.tendsto_atTop
  let Q'' := Q.refineOriginal sel hSel
  let R'' := R.refineOriginal sel hSel
  let ACT := oldActual.refineOriginal hSel
  let W (i : Fin (m+1)) := w i ∘ κ
  have hFirst : W 0 = ε ∘ sel := by
    funext n
    exact congrFun hwFirst (κ n)
  have hLast : W (Fin.last m) = ρ ∘ sel := by
    funext n
    exact congrFun hwLast (κ n)
  have hStart : ∀ᶠ n in atTop,W 0 n = |P.scale inner (sel n)| := by
    exact hκ.tendsto_atTop.eventually hFirst'
  have hOuter' (j : Fin N) (hj : NativeAffineParent
      (fun j ↦ P.center j ∘ sel) (fun j ↦ P.scale j ∘ sel) P.attachment inner j) :
      ∃ γ > 0, ∀ᶠ n in atTop, γ*W (Fin.last m) n ≤ |P.scale j (sel n)| := by
    rw [hLast]
    exact hMajor hSel j hj
  have hCentre' : P.center inner ∘ sel = fun n ↦ (s (sel n):ℂ) +
      LInv (boundarySourceAffine top p₀ (c (sel n))) := by
    funext n
    have h := hK (sel n) (Nat.le_add_left K (α (κ n)))
    exact h.symm.trans (add_comm _ _)
  have hGap' (i : Fin m) (d : ℕ → ℝ) (hd : ∀ᶠ n in atTop,d n ≠ 0)
      (hI : RadialBelow (W i.castSucc) d) (hJ : RadialBelow d (W i.succ)) :
      ∀ j,RadialBelow (nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j (W 0)) d ∨
        RadialBelow d (nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j (W 0)) := by
    have hh := native_radial_gap_exclusion_refine
      (fun j ↦ nativeRadialDistance P'.center inner j (ε ∘ τ))
      (hw i.castSucc) (hw i.succ) (hwRad _ _ (by change i.val < i.val+1; omega))
      (hGap i) hκ hd hI hJ
    intro j
    have hEq : nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j (W 0) =
        nativeRadialDistance P'.center inner j (ε ∘ τ) ∘ κ := by
      funext n
      simp only [nativeRadialDistance,Function.comp_def,hFirst,sel,P',PhysicalAffinePacking.refineOriginal]
    rw [hEq]
    exact hh j
  have hAncestor (i : SignedBoundaryNeckMiddleIndex m) (j : Fin N) (q : ℂ) (hq : q ∈ P.attachment j)
      (hPt : Tendsto (fun n ↦ (P.center inner (sel n)-P.center j (sel n))/(P.scale j (sel n):ℂ))
        atTop (𝓝 q)) (hSc : Tendsto (fun n ↦ P.scale inner (sel n)/P.scale j (sel n)) atTop (𝓝 0)) :
      Tendsto (fun n ↦ W i.1 n/P.scale j (sel n)) atTop (𝓝 0) := by
    obtain ⟨γ,hγ,hn⟩ := hMajor hSel j ⟨q,hq,hPt,hSc⟩
    exact signed_middle_width_ratio_of_outer_bound (fun n ↦ hw _ (κ n)) (fun n ↦ hρ (sel n))
      ((hwOuter i).comp hκ.tendsto_atTop) hγ hn
  refine ⟨⟨sel,hSel,m,hm,W,(fun i n ↦ hw i (κ n)),(fun i ↦ (hw₀ i).comp hκ.tendsto_atTop),
    hFirst,hLast,(fun i j h ↦ (hwRad i j h).comp hκ.tendsto_atTop),F,?_,?_⟩,
    points,hSources,hFmem,hAncestor⟩
  · intro i T hT hTF
    exact compact_boundary_actual_clean_fixed_lens_mass_tendsto_zero
      g Q'' R'' hMax ACT inner top hL hU hCut hNeg hPos hp
      (TSel.eventually hData) (c := c ∘ sel) (d := W i.1) (fun n ↦ hReal (sel n))
      (hc.comp TSel) (fun n ↦ hw i.1 (κ n)) ((hw₀ i.1).comp hκ.tendsto_atTop)
      hCentre' ((hInner i).comp hκ.tendsto_atTop) (hAncestor i) (F i) (hF i)
      (fun U hU hDis j ↦ hTests i U hU hDis j) (TSel.eventually hB) hT hTF
  · exact compact_packed_signed_clean_ring_in_each_gap_of_ancestor_bound
      g Q'' R'' hMax ACT inner top hL hU hCut hNeg hPos hp
      (TSel.eventually hData) (c := c ∘ sel) (fun n ↦ hReal (sel n)) (hc.comp TSel) hCentre'
      W (fun i n ↦ hw i (κ n))
      (fun i j h ↦ (hwRad i j h).comp hκ.tendsto_atTop) hStart hOuter' hGap' (TSel.eventually hB)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_compact_packed_signed_clean_bands_with_sources_of_ancestor_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_compact_packed_signed_clean_bands_with_sources_of_ancestor_bound

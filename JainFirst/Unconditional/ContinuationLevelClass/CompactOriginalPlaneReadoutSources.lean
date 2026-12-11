module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorPhysicalChain
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources

/-! Retain the actual compact plane packet before the band-chain
reindexing: literal widths, genuine old-source alternatives, exact finite
exception membership, original clean masses, and the same ordered marks.
The original maximum supplies every clean test. No minimality is inferred
for an arbitrary exceptional set. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}
  {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- The original compact maximal packing produces one ordered plane
readout together with the exact old charts behind its finite exceptional
sets. Preserve the same original selection, source windows, clean lens
masses and endpoint marks. The coarse root itself need not be interior:
only the stated physical outer balls require interior clearance. -/
theorem compact_original_plane_readout_with_sources_of_actual_maximality
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut)) (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner : Fin N) {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop,0 < ρ n)
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : RadialBelow (fun n ↦ |P.scale inner n|) ρ)
    (hHierarchy :
      (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop, ρ n ≤ U * |P.scale j n|)
    (hClear : let s := a (level (Q.root inner)) ∘ R.select
      ∀ᶠ n in atTop, ball (P.center inner n-(s n:ℂ)) (ρ n) ⊆ OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {x y : X} {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo (0:ℝ) rParent,
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n:ℂ)+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ t ≥ rChild,
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n:ℂ)+((|P.scale inner n| * t:ℝ):ℂ)))) atTop (𝓝 (child t))) :
    let root := Q.root inner
    let s := a (level root) ∘ R.select
    let c (n : ℕ) := P.center inner n-(s n:ℂ)
    ∃ (sel : ℕ → ℕ) (m : ℕ) (width : Fin (m+1) → ℕ → ℝ)
      (points : InteriorNeckMiddleIndex m → Fin N → Option ℂ)
      (F : InteriorNeckMiddleIndex m → Finset ℂ),
      StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧ 0 < m ∧
      (∀ i n,0 < width i n) ∧
      (∀ i,Tendsto (width i) atTop (𝓝 0)) ∧
      (∀ i j,i < j → RadialBelow (width i) (width j)) ∧
      width 0 = (fun n ↦ |P.scale inner (sel n)|) ∧
      width (Fin.last m) = ρ ∘ sel ∧
      (∀ i j,IntermediateLensOldChart (P.center inner ∘ sel) (P.center j ∘ sel)
        (width i.1) (P.scale j ∘ sel) (P.attachment j) (points i j)) ∧
      (∀ i z,z ∈ F i ↔ z = 0 ∨ ∃ j,points i j = some z) ∧
      (∀ i T,IsCompact T → Disjoint T (F i : Set ℂ) → ∀ k : ℕ,∀ᶠ n in atTop,
        Disjoint (physicalBubbleFootprint (P.center inner (sel n)) (width i.1 n) T)
          (oldNativeTrimUnion P.center P.scale P.domain P.attachment (sel n) k)) ∧
      (∀ i : InteriorNeckMiddleIndex m,
        Tendsto (fun n ↦ P.scale inner (sel n)/width i.1 n) atTop (𝓝 0)) ∧
      (∀ (i : InteriorNeckMiddleIndex m) j z,z ∈ P.attachment j →
        Tendsto (fun n ↦ (P.center inner (sel n)-P.center j (sel n))/
          (P.scale j (sel n):ℂ)) atTop (𝓝 z) →
        Tendsto (fun n ↦ P.scale inner (sel n)/P.scale j (sel n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ width i.1 n/P.scale j (sel n)) atTop (𝓝 0)) ∧
      (∀ (i : Fin m) (d : ℕ → ℝ),(∀ᶠ n in atTop,d n ≠ 0) →
        RadialBelow (width i.castSucc) d → RadialBelow d (width i.succ) →
        ∀ j,RadialBelow (nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j
          (fun n ↦ |P.scale inner (sel n)|)) d ∨
          RadialBelow d (nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j
            (fun n ↦ |P.scale inner (sel n)|))) ∧
      CompactBubbleLocalDatum u (P.subsequence ∘ sel) (s ∘ sel) (D' root) (p root) ∧
      (∀ i,∀ᶠ n in atTop,MapsTo L (ball (c (sel n)) (width i n))
        (L '' (OpenC ∩ ball (LInv (p root)) 1))) ∧
      (∀ i T,IsCompact T → T ⊆ (F i : Set ℂ)ᶜ →
        Tendsto (fun n ↦ ∫ z in T,(width i.1 n)^2 *
          selectedShiftedBubbleDensity u (P.subsequence ∘ sel) (s ∘ sel) n
            (planeRescale (c (sel n)) (width i.1 n) z)) atTop (𝓝 0)) ∧
      ∃ mark : NativeInteriorOrderedMarkReadout
        (selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel))
        (c ∘ sel) width univ x y F,
        ∀ i,mark.mark i = x := by
  classical
  let ε (n : ℕ) := |P.scale inner n|
  have hε : ∀ᶠ n in atTop,0 < ε n := (P.scale_nonzero inner).mono fun _ hn ↦ abs_pos.2 hn
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    simpa only [abs_zero] using (hActual.shapes.anchors.anchor inner).2.abs
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hε.and hρ)
  let ν (n : ℕ) := n+k
  have hν : StrictMono ν := fun _ _ hab ↦ Nat.add_lt_add_right hab _
  have hνp (n : ℕ) := hk (ν n) (by dsimp [ν]; omega)
  obtain ⟨α,m,w,_old,hα,_,hm,hw,hw₀,hwFirst,hwLast,_hDist,hRad,hGap⟩ :=
    exists_fin_ordered_literal_native_radial_widths (fun j ↦ P.center j ∘ ν) inner
      (fun n ↦ (hνp n).1) (fun n ↦ (hνp n).2)
      (hε₀.comp hν.tendsto_atTop) (hρ₀.comp hν.tendsto_atTop)
      (hRatio.comp hν.tendsto_atTop) (P.strict.comp hν)
  let τ := ν ∘ α
  have hτ : StrictMono τ := hν.comp hα
  let P' := P.refineOriginal τ hτ
  let _ : Fintype (InteriorNeckMiddleIndex m) := Fintype.ofFinite _
  have hwFirst' : w 0 = fun n ↦ |P'.scale inner n| := hwFirst
  have hwLast' : w (Fin.last m) = ρ ∘ τ := hwLast
  have hHierarchy' :
      (¬ ∃ j, NativeAffineParent P'.center P'.scale P'.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P' inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop, w (Fin.last m) n ≤ U * |P'.scale j n| := by
    rw [hwLast']
    exact native_ghost_hierarchy_refineOriginal P hτ inner hHierarchy
  have hInner (i : InteriorNeckMiddleIndex m) :
      Tendsto (fun n ↦ P'.scale inner n / w i.1 n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    have h : RadialBelow (w 0) (w i.1) := hRad _ _ (Fin.pos_iff_ne_zero.2 i.2.1)
    change Tendsto (fun n ↦ w 0 n / w i.1 n) atTop (𝓝 0) at h
    rw [hwFirst'] at h
    refine h.congr fun n ↦ ?_
    show |P'.scale inner n| / w i.1 n = |P'.scale inner n / w i.1 n|
    rw [abs_div,abs_of_pos (hw i.1 n)]
  have hClosed (j : Fin N) : IsClosed (P'.domain j) := by
    rcases P'.domain_native j with h | h
    · exact h.symm ▸ isClosed_univ
    · exact h.symm ▸ (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨ξ,points,F,hξ,_,hSources,hFmem,hTests⟩ :=
    exists_interior_common_finite_old_fences_with_sources
    P'.center P'.scale P'.domain P'.attachment inner (fun i : InteriorNeckMiddleIndex m ↦ w i.1)
    (fun i ↦ hw i.1) P'.scale_nonzero hClosed hInner (P'.pair inner)
    (native_ordered_ghost_ancestor_control_of_nearest_outer (P := P') inner w hw hRad hHierarchy') P'.strict
  have hF (i : InteriorNeckMiddleIndex m) : (0 : ℂ) ∈ F i :=
    (hFmem i 0).2 (Or.inl rfl)
  let sel := τ ∘ ξ
  have hSel : StrictMono sel := hτ.comp hξ
  let P'' := P.refineOriginal sel hSel
  let Q'' := Q.refineOriginal sel hSel
  let R'' := R.refineOriginal sel hSel
  let W (i : Fin (m+1)) := w i ∘ ξ
  let floor := ε ∘ sel
  have hWFirst : W 0 = fun n ↦ |P''.scale inner n| := by
    funext n
    exact congrFun hwFirst' (ξ n)
  have hWLast : W (Fin.last m) = ρ ∘ sel := by
    funext n
    exact congrFun hwLast' (ξ n)
  have hGap' (i : Fin m) (d : ℕ → ℝ) (hd : ∀ᶠ n in atTop,d n ≠ 0)
      (hI : RadialBelow (W i.castSucc) d) (hJ : RadialBelow d (W i.succ)) :
      ∀ j, RadialBelow (nativeRadialDistance P''.center inner j floor) d ∨
        RadialBelow d (nativeRadialDistance P''.center inner j floor) :=
    native_radial_gap_exclusion_refine
      (fun j ↦ nativeRadialDistance P'.center inner j (ε ∘ τ))
      (hw i.castSucc) (hw i.succ) (hRad _ _ (by change i.val < i.val+1; omega))
      (hGap i) hξ hd hI hJ
  have hHierarchy'' :
      (¬ ∃ j, NativeAffineParent P''.center P''.scale P''.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P'' inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop, W (Fin.last m) n ≤ U * |P''.scale j n| := by
    rw [hWLast]
    exact native_ghost_hierarchy_refineOriginal P hSel inner hHierarchy
  have hLens (i : InteriorNeckMiddleIndex m) (T : Set ℂ) (hT : IsCompact T)
      (hTF : Disjoint T (F i : Set ℂ)) (k : ℕ) : ∀ᶠ n in atTop,
      Disjoint (physicalBubbleFootprint (P''.center inner n) (W i.1 n) T)
        (oldNativeTrimUnion P''.center P''.scale P''.domain P''.attachment n k) :=
    hTests i T hT hTF k
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  have hOut' (t : ℝ) (ht : t ∈ Ioo 0 rParent) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel) n
        (L (c (sel n)+((W (Fin.last m) n*t:ℝ):ℂ)))) atTop (𝓝 (parent t)) := by
    rw [hWLast]
    exact (hOut t ht).comp hSel.tendsto_atTop
  have hIn' (t : ℝ) (ht : t ≥ rChild) :
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel) n
        (L (c (sel n)+((W 0 n*t:ℝ):ℂ)))) atTop (𝓝 (child t)) := by
    rw [hWFirst]
    exact (hIn t ht).comp hSel.tendsto_atTop
  have hClear' : ∀ᶠ n in atTop, ball (c (sel n)) (W (Fin.last m) n) ⊆ OpenC := by
    rw [hWLast]
    exact hSel.tendsto_atTop.eventually hClear
  have hFloor : ∀ᶠ n in atTop, floor n ≤ (1:ℝ)*W 0 n :=
    Eventually.of_forall fun n ↦ by rw [hWFirst,one_mul]; exact le_rfl
  have hWpos (i : Fin (m+1)) (n : ℕ) : 0 < W i n := hw i (ξ n)
  have hWlim (i : Fin (m+1)) : Tendsto (W i) atTop (𝓝 0) :=
    (hw₀ i).comp hξ.tendsto_atTop
  have hWrad (i j : Fin (m+1)) (hij : i < j) : RadialBelow (W i) (W j) :=
    (hRad i j hij).comp hξ.tendsto_atTop
  have hLensMass (i : InteriorNeckMiddleIndex m) (T : Set ℂ) (hT : IsCompact T)
      (hTF : T ⊆ (F i : Set ℂ)ᶜ) :
      Tendsto (fun n ↦ ∫ z in T,(W i.1 n)^2 *
        selectedShiftedBubbleDensity u (P.subsequence ∘ sel) (s ∘ sel) n
          (planeRescale (c (sel n)) (W i.1 n) z)) atTop (𝓝 0) := by
    have hSource (U : Set ℂ) (hU : IsCompact U) : ∀ᶠ n in atTop,
        MapsTo (planeRescale (c (sel n)) (W i.1 n)) U OpenC := by
      have hSmall := hWrad i.1 (Fin.last m) (lt_of_le_of_ne (Fin.le_last _) i.2.2)
      filter_upwards [hClear',interior_neck_lens_compact_eventually_in_outer_ball
        (c := c ∘ sel) (hWpos i.1) (hWpos (Fin.last m)) hSmall one_pos hU]
        with n hn hUin
      exact hUin.mono_right (by simpa only [one_mul,Function.comp_apply] using hn)
    exact compact_actual_fenced_clean_fixed_lens_native_mass_tendsto_zero
      g Q'' R'' hMax (hActual.refineOriginal hSel) hCut hNeg hPos inner
      (hWpos i.1) (hWlim i.1) ((hInner i).comp hξ.tendsto_atTop)
      (native_ordered_ghost_ancestor_control_of_nearest_outer (P := P'') inner W
        hWpos hWrad hHierarchy'' i)
      (F i) (hF i) (hLens i) hSource
      (hSel.tendsto_atTop.eventually hData) (hSel.tendsto_atTop.eventually hB) hT hTF
  obtain ⟨ψ,hψ,hOrig,hData',hBalls,mark,hEdges⟩ := compact_actual_maximal_interior_ordered_marks_on_original_selection
    g Q'' R'' hMax (hActual.refineOriginal hSel) hCut hNeg hPos inner hm W
    (fun i n ↦ hw i (ξ n)) (fun i ↦ (hw₀ i).comp hξ.tendsto_atTop)
    (fun i j hij ↦ (hRad i j hij).comp hξ.tendsto_atTop) hWFirst
    (fun n ↦ abs_nonneg _) hFloor F hF hHierarchy'' hGap' hLens hClear'
    (hSel.tendsto_atTop.eventually hData) (hSel.tendsto_atTop.eventually hB)
    hParent hChild hrParent hOut' hIn'
  let orig := sel ∘ ψ
  have hOrigSel : StrictMono orig := hSel.comp hψ
  let P''' := P.refineOriginal orig hOrigSel
  let W' (i : Fin (m+1)) := W i ∘ ψ
  have hWFirst' : W' 0 = fun n ↦ |P.scale inner (orig n)| := by
    funext n
    exact congrFun hWFirst (ψ n)
  have hWLast' : W' (Fin.last m) = ρ ∘ orig := by
    funext n
    exact congrFun hWLast (ψ n)
  have hHierarchy''' :
      (¬ ∃ j, NativeAffineParent P'''.center P'''.scale P'''.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P''' inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,W' (Fin.last m) n ≤ U * |P'''.scale j n| := by
    rw [hWLast']
    exact native_ghost_hierarchy_refineOriginal P hOrigSel inner hHierarchy
  have hGap'' (i : Fin m) (d : ℕ → ℝ) (hd : ∀ᶠ n in atTop,d n ≠ 0)
      (hI : RadialBelow (W' i.castSucc) d) (hJ : RadialBelow d (W' i.succ)) :
      ∀ j,RadialBelow (nativeRadialDistance P'''.center inner j (ε ∘ orig)) d ∨
        RadialBelow d (nativeRadialDistance P'''.center inner j (ε ∘ orig)) :=
    native_radial_gap_exclusion_refine
      (fun j ↦ nativeRadialDistance P''.center inner j floor)
      (hWpos i.castSucc) (hWpos i.succ) (hWrad _ _ (by change i.val < i.val+1; omega))
      (hGap' i) hψ hd hI hJ
  have hAll (i : Fin (m+1)) : mark.mark i = x := by
    have hConst : ∀ j : Fin (m+1),mark.mark j = mark.mark 0 := by
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ k hk => exact (hEdges k).trans hk
    exact (hConst i).trans ((hConst (Fin.last m)).symm.trans mark.last)
  refine ⟨orig,m,W',points,F,hOrigSel,hOrig,hm,
    (fun i n ↦ hWpos i (ψ n)),
    (fun i ↦ (hWlim i).comp hψ.tendsto_atTop),
    (fun i j hij ↦ (hWrad i j hij).comp hψ.tendsto_atTop),
    hWFirst',hWLast',?_,hFmem,?_,?_,?_,hGap'',hData',hBalls,?_,mark,hAll⟩
  · intro i j
    exact (hSources i j).refine hψ
  · intro i T hT hDis k
    exact hψ.tendsto_atTop.eventually (hTests i T hT hDis k)
  · intro i
    exact ((hInner i).comp hξ.tendsto_atTop).comp hψ.tendsto_atTop
  · intro i
    exact native_ordered_ghost_ancestor_control_of_nearest_outer (P := P''') inner W'
      (fun j n ↦ hWpos j (ψ n))
      (fun j k hjk ↦ (hWrad j k hjk).comp hψ.tendsto_atTop) hHierarchy''' i
  · intro i T hT hTF
    exact (hLensMass i T hT hTF).comp hψ.tendsto_atTop

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_original_plane_readout_with_sources_of_actual_maximality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_original_plane_readout_with_sources_of_actual_maximality

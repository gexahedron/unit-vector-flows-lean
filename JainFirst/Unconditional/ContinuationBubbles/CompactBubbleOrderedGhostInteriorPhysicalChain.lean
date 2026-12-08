module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorAssembled
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorEndpointChain
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorLiteralWidths
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestInteriorCommonFences

/-! True compact interior necks, from literal prescribed endpoint rays
to an original physical sample chain. The old represented cores and
intervening radial widths are constructed here, not passed as callbacks. -/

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

/-- The actual compact continuation maps and their maximal expanded
packing prove a true interior neck chain across any finitely occupied
intermediate old distances. Endpoint widths are literal, the finite
exceptional sets come from old cores, and both endpoint samples come
from their original rays. -/
theorem compact_actual_maximal_interior_physical_neck_chain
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
    ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ sel) y x) := by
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
  obtain ⟨ξ,F,hξ,_,hF,hTests⟩ := exists_interior_common_finite_old_fences
    P'.center P'.scale P'.domain P'.attachment inner (fun i : InteriorNeckMiddleIndex m ↦ w i.1)
    (fun i ↦ hw i.1) P'.scale_nonzero hClosed hInner (P'.pair inner)
    (native_ordered_ghost_ancestor_control_of_nearest_outer (P := P') inner w hw hRad hHierarchy') P'.strict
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
  obtain ⟨ψ,hψ,hOrig,_,hBalls,mark,hEdges⟩ := compact_actual_maximal_interior_ordered_marks_on_original_selection
    g Q'' R'' hMax (hActual.refineOriginal hSel) hCut hNeg hPos inner hm W
    (fun i n ↦ hw i (ξ n)) (fun i ↦ (hw₀ i).comp hξ.tendsto_atTop)
    (fun i j hij ↦ (hRad i j hij).comp hξ.tendsto_atTop) hWFirst
    (fun n ↦ abs_nonneg _) hFloor F hF hHierarchy'' hGap' hLens hClear'
    (hSel.tendsto_atTop.eventually hData) (hSel.tendsto_atTop.eventually hB)
    hParent hChild hrParent hOut' hIn'
  have hCenter : ∀ᶠ n in atTop, (c (sel (ψ n))).im ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [hBalls (Fin.last m)] with n hn
    have hh := hn (mem_ball_self (hw (Fin.last m) (ξ (ψ n))))
    obtain ⟨q,hq,heq⟩ := hh
    have he : q = c (sel (ψ n)) := Complex.equivRealProdCLM.injective heq
    exact he ▸ hq.1
  obtain ⟨χ,hχ,hStrict,hChain⟩ := mark.exists_original_physical_neck_band_chain hm hOrig
    ((s ∘ sel) ∘ ψ) hCenter hEdges
  exact ⟨(sel ∘ ψ) ∘ χ,(hSel.comp hψ).comp hχ,hStrict,hChain⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_maximal_interior_physical_neck_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_maximal_interior_physical_neck_chain

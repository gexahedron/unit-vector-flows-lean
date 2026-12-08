module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonOrdered
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualInterior
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximal
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionCases

/-! Exact compact selected ordered ghost marks for the bubble forest.
The source-and-clock conversion is separated from the proof of vanishing
fixed clean lens masses. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 StableExtraction StripCompactness ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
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

/-- The actual outer ball lies in the original open strip for a
coarse interior anchor. For a boundary coarse anchor, the ordered
readout can instead take the genuine relative interior clearance. -/
theorem compact_interior_ghost_outer_clearance_of_open_anchor
    {q : R2} (hq : q ∈ openStrip) {c : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hρ₀ : Tendsto ρ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ball (c n) (ρ n) ⊆ OpenC := by
  have hO : IsOpen OpenC := isOpen_Ioo.preimage Complex.continuous_im
  have hqO : LInv q ∈ OpenC := by
    change (L (LInv q)).2 ∈ Ioo (0 : ℝ) 1
    rwa [Complex.equivRealProdCLM.apply_symm_apply]
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hqO)
  filter_upwards [hc.eventually (ball_mem_nhds _ (half_pos hr)),
    hρ₀.eventually (Iio_mem_nhds (half_pos hr))] with n hn hR z hz
  have hD := mem_ball.1 hn
  have hz' := mem_ball.1 hz
  change ρ n < r/2 at hR
  apply hB
  apply mem_ball.2
  linarith [dist_triangle z (c n) (LInv q)]

/-- The native ordered marks of the actual compact selected
continuation sequence, read in its original horizontal coordinates.
Only the exact masses of fixed clean lens tests are used. -/
theorem compact_selected_interior_ordered_native_ghost_readout_of_clean_lens_mass
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hAnchors : FrozenPayloadPackingNativeAnchors level a R)
    (inner : Fin N) {m : ℕ} (hm : 0 < m)
    (w : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n, 0 < w i n)
    (hw₀ : ∀ i, Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (w i) (w j))
    (F : InteriorNeckMiddleIndex m → Finset ℂ)
    (hClear : ∀ᶠ n in atTop,
      ball (P.center inner n-((a (level (Q.root inner)) ∘ R.select) n : ℂ))
        (w (Fin.last m) n) ⊆ OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    (hLensMass : ∀ (i : InteriorNeckMiddleIndex m) T, IsCompact T → T ⊆ (↑(F i) : Set ℂ)ᶜ →
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ ∫ z in T, (w i.1 n)^2 * selectedShiftedBubbleDensity u P.subsequence s n
        (planeRescale (P.center inner n-(s n : ℂ)) (w i.1 n) z)) atTop (𝓝 0))
    {x y : X} {parent child : ℝ → X}
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x))
    (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n : ℂ)+(w (Fin.last m) n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ t ≥ rChild,
      let s := a (level (Q.root inner)) ∘ R.select
      Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
        (L (P.center inner n-(s n : ℂ)+(w 0 n*t : ℝ)))) atTop (𝓝 (child t))) :
    let root := Q.root inner
    let s := a (level root) ∘ R.select
    let c (n : ℕ) := P.center inner n-(s n : ℂ)
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (P.subsequence ∘ τ) ∧
      CompactBubbleLocalDatum u (P.subsequence ∘ τ) (s ∘ τ) (D' root) (p root) ∧
      (∀ i, ∀ᶠ n in atTop, MapsTo L (ball (c (τ n)) (w i (τ n)))
        (L '' (OpenC ∩ ball (LInv (p root)) 1))) ∧
      Nonempty (NativeInteriorOrderedMarkReadout
        (selectedBubbleWindowMap u (P.subsequence ∘ τ) (s ∘ τ))
        (c ∘ τ) (fun i ↦ w i ∘ τ) univ x y F) := by
  classical
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n : ℂ)
  let f := selectedBubbleWindowMap u P.subsequence s
  let G := selectedShiftedBubbleDensity u P.subsequence s
  let z₀ := LInv (p root)
  let O := OpenC ∩ ball z₀ 1
  let A := L '' closedBall z₀ 1
  let V₀ := L '' O
  let Ex (n : ℕ) : Prop := ∀ z ∈ O,
    LocalContinuationEquation (D' root) (f n) (L z) ∧ G n z = localContinuationDensity (D' root) (f n) (L z)
  let V (n : ℕ) := {z : R2 | Ex n} ∩ V₀
  have hEx : ∀ᶠ n in atTop, Ex n := hData
  have hc : Tendsto c atTop (𝓝 z₀) := (hAnchors.anchor inner).1
  have hO : IsOpen O := (isOpen_Ioo.preimage Complex.continuous_im).inter isOpen_ball
  have hA : IsCompact A := (isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous
  have hpA : p root ∈ A := ⟨z₀,mem_closedBall_self zero_le_one,Complex.equivRealProdCLM.apply_symm_apply _⟩
  have hV₀ : IsOpen V₀ := Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ hO
  have hV₀A : V₀ ⊆ A := image_mono (fun _ hz ↦ ball_subset_closedBall hz.2)
  have hV₀Strip : V₀ ⊆ closedStrip := by
    rintro _ ⟨z,hz,rfl⟩
    exact Ioo_subset_Icc_self hz.1
  have hV (n : ℕ) : IsOpen (V n) := by
    by_cases hn : Ex n
    · have he : V n = V₀ := by ext z; simp [V,hn]
      exact he.symm ▸ hV₀
    · have he : V n = ∅ := by ext z; simp [V,hn]
      exact he.symm ▸ isOpen_empty
  have hRead (n : ℕ) (z : ℂ) (hz : L z ∈ V n) :
      G n z = localContinuationDensity (D' root) (f n) (L z) := by
    obtain ⟨z',hz',heq⟩ := hz.2
    have hEq : z' = z := Complex.equivRealProdCLM.injective heq
    subst z'
    exact (hz.1 z hz').2
  have hEq (n : ℕ) (z : R2) (hz : z ∈ V n) : LocalContinuationEquation (D' root) (f n) z := by
    obtain ⟨z',hz',rfl⟩ := hz.2
    exact (hz.1 z' hz').1
  have hOuter : ∀ᶠ n in atTop, MapsTo L (ball (c n) (1*w (Fin.last m) n)) (V n) := by
    filter_upwards [hEx,hClear,hc.eventually (ball_mem_nhds _ (show (0:ℝ) < 1/2 by norm_num)),
      (hw₀ (Fin.last m)).eventually (Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
      with n hn hClearN hC hW z hz
    have hz0 : z ∈ ball (c n) (w (Fin.last m) n) := by simpa only [one_mul] using hz
    have hzn := mem_ball.1 hz0
    have hCn := mem_ball.1 hC
    change w (Fin.last m) n < 1/2 at hW
    have hz' : z ∈ ball z₀ 1 := by
      apply mem_ball.2
      linarith [dist_triangle z (c n) z₀]
    exact ⟨hn,mem_image_of_mem _ ⟨hClearN hz0,hz'⟩⟩
  have hVoid (i : InteriorNeckMiddleIndex m) (T : Set ℂ) (hT : IsCompact T)
      (hTF : T ⊆ (↑(F i) : Set ℂ)ᶜ) :
      Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c n) (w i.1 n) T,G n z)
        atTop (𝓝 0) := by
    exact native_interior_lens_zero_mass_original_footprint hT (fun n ↦ (hw i.1 n).ne')
      (hLensMass i T hT hTF)
  have he := compact_neck_euclidean_smoothEmbedding (E := E)
  obtain ⟨τ,hτ,hστ,hSource,hMark⟩ := exists_native_interior_ordered_mark_readout hm P.strict
    (sphereProductForm_isSymplectic (Dart E)) (D' root) he.isEmbedding he.contMDiff hA isCompact_univ
    hpA (mem_univ x) (mem_univ y) hV (fun _ ↦ inter_subset_right.trans hV₀A)
    (fun n ↦ (compact_bubble_window_smooth u P.subsequence s n).mono
      (inter_subset_right.trans hV₀Strip))
    (fun n ↦ mapsTo_univ _ _) hEq hc w hw hw₀ hRadial one_pos hOuter
    (fun n ↦ (selected_shifted_bubble_density_control u P.subsequence s n).1) hRead F hVoid
    (fun _ ↦ mem_univ _) (fun _ ↦ mem_univ _) hParent hChild hrParent hOut hIn
  refine ⟨τ,hτ,hστ,hτ.tendsto_atTop.eventually hData,?_,hMark⟩
  intro i
  filter_upwards [hSource i] with n hn
  simpa only [one_mul] using hn.mono_right (inter_subset_right : V (τ n) ⊆ V₀)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_interior_ordered_native_ghost_readout_of_clean_lens_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_interior_ordered_native_ghost_readout_of_clean_lens_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_interior_ghost_outer_clearance_of_open_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_interior_ghost_outer_clearance_of_open_anchor

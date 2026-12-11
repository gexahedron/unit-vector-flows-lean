module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneOccupiedUniform
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostFencedReadout
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleExtractionCases

/-! Locally uniform occupied-plane convergence for the original compact
comparison. The compact local equation is used only on its actual complex
source ball. Its intersection with the real-product source ball supplies
the generic native window; these balls are not identified. The already
chosen ordered readout, its finite exceptional sets and its original
clock are retained. Actual maximality supplies the fixed clean masses. -/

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
local notation "Y" => (Dart E → Vec3)
local notation "Ω" => sphereProductForm (Dart E)
local notation "I" => sphereProductModel (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR I
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}

/-- Genuine compact local data supply the native plane windows on the
same sequence and shift. The original physical outer balls must have
interior clearance; the coarse limiting anchor may be on a boundary. -/
theorem compact_local_datum_native_plane_open_windows
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {Dloc : ContinuationData Ω} {q : R2}
    (hData : CompactBubbleLocalDatum u σ s Dloc q)
    {c : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, ball (c n) (ρ n) ⊆ OpenC) :
    Nonempty (NativePackedPlaneOpenWindows Dloc u σ s q univ c ρ) := by
  classical
  let z₀ := LInv q
  let B := ball z₀ 1 ∩ L ⁻¹' ball q 1
  let O := OpenC ∩ B
  let V₀ := L '' O
  let f := selectedBubbleWindowMap u σ s
  let G := selectedShiftedBubbleDensity u σ s
  let Good (n : ℕ) : Prop := ∀ z ∈ OpenC ∩ ball z₀ 1,
    LocalContinuationEquation Dloc (f n) (L z) ∧
      G n z = localContinuationDensity Dloc (f n) (L z)
  let V (n : ℕ) := {z : R2 | Good n} ∩ V₀
  have hGood : ∀ᶠ n in atTop, Good n := hData
  have hBOpen : IsOpen B :=
    isOpen_ball.inter (isOpen_ball.preimage Complex.equivRealProdCLM.continuous)
  have hzB : z₀ ∈ B := by
    refine ⟨mem_ball_self one_pos,?_⟩
    change L (LInv q) ∈ ball q 1
    rw [Complex.equivRealProdCLM.apply_symm_apply]
    exact mem_ball_self one_pos
  have hO : IsOpen O :=
    (isOpen_Ioo.preimage Complex.continuous_im).inter hBOpen
  have hV₀ : IsOpen V₀ := Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ hO
  have hLocal : V₀ ⊆ openStrip ∩ ball q 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hz.1,hz.2.2⟩
  have hClosed : V₀ ⊆ closedStrip := fun _ hz ↦
    Ioo_subset_Icc_self (hLocal hz).1
  have hV (n : ℕ) : IsOpen (V n) := by
    by_cases hn : Good n
    · have he : V n = V₀ := by ext z; simp [V,hn]
      exact he.symm ▸ hV₀
    · have he : V n = ∅ := by ext z; simp [V,hn]
      exact he.symm ▸ isOpen_empty
  have hEq (n : ℕ) (z : R2) (hz : z ∈ V n) :
      LocalContinuationEquation Dloc (f n) z := by
    obtain ⟨z',hz',rfl⟩ := hz.2
    exact (hz.1 z' ⟨hz'.1,hz'.2.1⟩).1
  have hRead (n : ℕ) (z : ℂ) (hz : L z ∈ V n) :
      G n z = localContinuationDensity Dloc (f n) (L z) := by
    obtain ⟨z',hz',heq⟩ := hz.2
    have he : z' = z := Complex.equivRealProdCLM.injective heq
    subst z'
    exact (hz.1 z ⟨hz'.1,hz'.2.1⟩).2
  have hSmall : ∀ᶠ n in atTop, ball (c n) (ρ n) ⊆ B := by
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 (hBOpen.mem_nhds hzB)
    filter_upwards [hc.eventually (ball_mem_nhds _ (half_pos hr)),
      hρ₀.eventually (Iio_mem_nhds (half_pos hr))] with n hn hρ z hz
    apply hR
    apply mem_ball.2
    have hz' := mem_ball.1 hz
    have hn' := mem_ball.1 hn
    change ρ n < r/2 at hρ
    linarith [dist_triangle z (c n) z₀]
  have hOuter : ∀ᶠ n in atTop, MapsTo L (ball (c n) (ρ n)) (V n) := by
    filter_upwards [hGood,hClear,hSmall] with n hn hC hS z hz
    exact ⟨hn,mem_image_of_mem _ ⟨hC hz,hS hz⟩⟩
  exact ⟨⟨V,hV,(fun _ ↦ inter_subset_right.trans hLocal),
    (fun n ↦ (compact_bubble_window_smooth u σ s n).mono
      (inter_subset_right.trans hClosed)),
    (fun _ ↦ mapsTo_univ _ _),hEq,hRead,hOuter⟩⟩

/-- Every occupied middle lens converges locally uniformly to the same
mark already stored in R. No new readout or subsequence is selected. -/
theorem compact_selected_ordered_plane_ghosts_locally_uniform
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {Dloc : ContinuationData Ω} {q : R2}
    (hData : CompactBubbleLocalDatum u σ s Dloc q)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    {m : ℕ} (w : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n, 0 < w i n)
    (hw₀ : ∀ i, Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (w i) (w j))
    (hClear : ∀ᶠ n in atTop, ball (c n) (w (Fin.last m) n) ⊆ OpenC)
    (F : InteriorNeckMiddleIndex m → Finset ℂ) {x y : X}
    (R : NativeInteriorOrderedMarkReadout
      (selectedBubbleWindowMap u σ s) c w univ x y F)
    (hMass : ∀ (i : InteriorNeckMiddleIndex m) T,
      IsCompact T → T ⊆ (F i : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in T, (w i.1 n)^2 *
        selectedShiftedBubbleDensity u σ s n
          (planeRescale (c n) (w i.1 n) z)) atTop (𝓝 0)) :
    ∀ i : InteriorNeckMiddleIndex m,
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u σ s n
          (L (planeRescale (c n) (w i.1 n) z)))
        (fun _ ↦ R.mark i.1) atTop (F i : Set ℂ)ᶜ := by
  obtain ⟨V⟩ := compact_local_datum_native_plane_open_windows
    hData hc (hw₀ (Fin.last m)) hClear
  let e : R2 × X → R2 × Y := Prod.map id (sphereProductInclusion (Dart E))
  have he : Isometry e :=
    isometry_id.prodMap (sphereProductInclusion_isometry (Dart E))
  have heS : ContMDiff IG 𝓘(ℝ,R2 × Y) ∞ e :=
    (compact_bubble_graph_embedding (E := E)).contMDiff
  intro i
  exact native_selected_occupied_plane_lens_locally_uniform
    (sphereProductForm_isSymplectic (Dart E)) Dloc
    (isCompact_univ : IsCompact (univ : Set X)) he heS V
    (hw (Fin.last m)) (hw i.1) (hw₀ i.1)
    (hRadial _ _ (lt_of_le_of_ne (Fin.le_last _) i.2.2))
    (F i) (R.confined i.1) (hMass i) (fun z hz ↦ R.ghost i z hz)

variable {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p
    (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- Actual cardinal maximality and the existing clean physical fences
supply every mass used by the compact occupied-plane upgrade. The supplied
readout Rmark, its finite exceptions, all widths and the original clock
are unchanged. There is no target-image or convergence hypothesis beyond
the pointwise marks already contained in that readout. -/
theorem compact_actual_ordered_plane_ghosts_locally_uniform
    (g : FrozenPayloadRootGap D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ))
    {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin nLevels} {a : Fin nLevels → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    {loCut hiCut : ℝ} (hCut : loCut ≤ hiCut) {Pminus Pplus : StripData Ω}
    (hNeg : D.ExactOnStripData Pminus (Iic loCut))
    (hPos : D.ExactOnStripData Pplus (Ici hiCut))
    (inner : Fin N) {m : ℕ}
    (w : Fin (m+1) → ℕ → ℝ) (hw : ∀ i n, 0 < w i n)
    (hw₀ : ∀ i, Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (w i) (w j))
    (hW0 : w 0 = fun n ↦ |P.scale inner n|)
    (F : InteriorNeckMiddleIndex m → Finset ℂ) (hF0 : ∀ i, (0 : ℂ) ∈ F i)
    (hAd : ∀ (i : InteriorNeckMiddleIndex m) j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ w i.1 n/P.scale j n) atTop (𝓝 0))
    (hLens : ∀ (i : InteriorNeckMiddleIndex m) T,
      IsCompact T → Disjoint T (F i : Set ℂ) → ∀ k : ℕ,
      ∀ᶠ n in atTop, Disjoint
        (physicalBubbleFootprint (P.center inner n) (w i.1 n) T)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n k))
    (hClear : ∀ᶠ n in atTop,
      ball (P.center inner n-((a (level (Q.root inner)) ∘ R.select) n : ℂ))
        (w (Fin.last m) n) ⊆ OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {x y : X}
    (Rmark : NativeInteriorOrderedMarkReadout
      (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select))
      (fun n ↦ P.center inner n-((a (level (Q.root inner)) ∘ R.select) n : ℂ))
      w univ x y F) :
    ∀ i : InteriorNeckMiddleIndex m,
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u P.subsequence
          (a (level (Q.root inner)) ∘ R.select) n
          (L (planeRescale
            (P.center inner n-((a (level (Q.root inner)) ∘ R.select) n : ℂ))
            (w i.1 n) z)))
        (fun _ ↦ Rmark.mark i.1) atTop (F i : Set ℂ)ᶜ := by
  have hc := (hActual.shapes.anchors.anchor inner).1
  refine compact_selected_ordered_plane_ghosts_locally_uniform
    hData hc w hw hw₀ hRadial hClear F Rmark ?_
  intro i T hT hTF
  have hLo : (0 : Fin (m+1)) < i.1 := Fin.pos_iff_ne_zero.2 i.2.1
  have hSmall : Tendsto (fun n ↦ P.scale inner n/w i.1 n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero (fun n ↦ P.scale inner n/w i.1 n)).2
    have h := hRadial _ _ hLo
    change Tendsto (fun n ↦ w 0 n/w i.1 n) atTop (𝓝 0) at h
    rw [hW0] at h
    refine h.congr fun n ↦ ?_
    change |P.scale inner n| / w i.1 n = |P.scale inner n / w i.1 n|
    rw [abs_div,abs_of_pos (hw i.1 n)]
  let s := a (level (Q.root inner)) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n : ℂ)
  have hSource (U : Set ℂ) (hU : IsCompact U) :
      ∀ᶠ n in atTop, MapsTo (planeRescale (c n) (w i.1 n)) U OpenC := by
    have hRatio := hRadial i.1 (Fin.last m)
      (lt_of_le_of_ne (Fin.le_last _) i.2.2)
    filter_upwards [hClear,interior_neck_lens_compact_eventually_in_outer_ball
      (c := c) (hw i.1) (hw (Fin.last m)) hRatio
      (show (0 : ℝ) < 1 by norm_num) hU] with n hn hC
    exact hC.mono_right (by simpa only [one_mul] using hn)
  exact compact_actual_fenced_clean_fixed_lens_native_mass_tendsto_zero
    g Q R hMax hActual hCut hNeg hPos inner (hw i.1) (hw₀ i.1)
    hSmall (hAd i) (F i) (hF0 i) (hLens i) hSource hData hB hT hTF

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_local_datum_native_plane_open_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_local_datum_native_plane_open_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_ordered_plane_ghosts_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_ordered_plane_ghosts_locally_uniform

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_ordered_plane_ghosts_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_ordered_plane_ghosts_locally_uniform

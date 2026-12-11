module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCompactPlaneOccupiedUniform
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneVacantWholeMark
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualInterior
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneCleanMassInput

/-! Whole vacant plane bands of the original compact comparison.

Actual maximality supplies the generic fixed-clean mass interface on
every strict original refinement. The already proved clean-ring and
interior shell localization then control each full vacant annulus around
the same ordered outer mark. No target-image premise, replacement
readout, or extra selector is introduced. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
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

/-- Whole vacant-band control for the already supplied compact ordered
readout. The clean-ring hypothesis is the original native mass statement;
the image estimate is supplied by interior shell localization. -/
theorem compact_selected_ordered_plane_vacant_whole_mark
    {σ : ℕ → ℕ} {s : ℕ → ℝ} {Dloc : ContinuationData Ω} {q : R2}
    (hData : CompactBubbleLocalDatum u σ s Dloc q)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n,0 < width i n)
    (hw₀ : ∀ i,Tendsto (width i) atTop (𝓝 0))
    (hRadial : ∀ i j,i < j → RadialBelow (width i) (width j))
    (hClear : ∀ᶠ n in atTop,ball (c n) (width (Fin.last m) n) ⊆ OpenC)
    (Z : InteriorNeckMiddleIndex m → Finset ℂ) {x y : X}
    (R : NativeInteriorOrderedMarkReadout
      (selectedBubbleWindowMap u σ s) c width univ x y Z)
    (hClean : ∀ (k : Fin m) (τ : ℕ → ℕ) (d : ℕ → ℝ),
      StrictMono τ → (∀ n,0 < d n) → Tendsto d atTop (𝓝 0) →
      RadialBelow (width k.castSucc ∘ τ) d → RadialBelow d (width k.succ ∘ τ) →
      ∃ κ : ℕ → ℕ,StrictMono κ ∧
        Tendsto (fun n ↦ ∫ z in planeRescale (c (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing,
          selectedShiftedBubbleDensity u σ s (τ (κ n)) z) atTop (𝓝 0)) :
    ∀ (k : Fin m) (U : Set X),U ∈ 𝓝 (R.mark k.succ) →
      ∃ A₀ > 0,∃ b₀ > 0,∀ A ≥ A₀,∀ b ∈ Ioo (0 : ℝ) b₀,∀ᶠ n in atTop,
        MapsTo (fun z ↦ selectedBubbleWindowMap u σ s n (L z))
          (interiorNeckAnnulus (c n) (width k.castSucc n*A) (width k.succ n*b)) U := by
  have hLe {i j : Fin (m+1)} (hij : i ≤ j) :
      ∀ᶠ n in atTop,width i n ≤ width j n := by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact Eventually.of_forall fun _ ↦ le_rfl
    · filter_upwards [(hRadial i j h).eventually (Iio_mem_nhds one_pos)] with n hn
      exact ((div_lt_one (hw j n)).1 hn).le
  intro k U hU
  have hSucc : k.succ ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change k.val+1 = 0 at hh
    omega
  obtain ⟨parent,_hPK,hParent,rParent,hrParent,hOut⟩ := R.outer k.succ hSucc
  have hClr : ∀ᶠ n in atTop,ball (c n) (width k.succ n) ⊆ OpenC := by
    filter_upwards [hClear,hLe (Fin.le_last k.succ)] with n hn hW z hz
    exact hn (ball_subset_ball hW hz)
  obtain ⟨V⟩ := compact_local_datum_native_plane_open_windows
    hData hc (hw₀ k.succ) hClr
  have he := compact_neck_euclidean_smoothEmbedding (E := E)
  exact native_selected_vacant_plane_whole_mark
    (sphereProductForm_isSymplectic (Dart E)) Dloc
    (isCompact_univ : IsCompact (univ : Set X)) he.isEmbedding he.isImmersion V hc
    (hw k.castSucc) (hw k.succ) (hw₀ k.succ)
    (hRadial _ _ (by change k.val < k.val+1; omega))
    (R.confined k.succ) hParent hrParent hOut (hClean k) hU

variable {ι : Type} {D' : ι → ContinuationData (sphereProductForm (Dart E))} {p : ι → R2}
  {δ₀ : ℝ} {N₀ N nLevels : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p
    (fun _ ↦ L₀) (fun _ ↦ L₁) (fun _ ↦ univ) P₀}

/-- The actual compact maximal packing provides the full generic
fixed-clean native mass interface, including every later strict clock.
No mass hypothesis is added. -/
theorem compact_actual_native_packed_plane_fixed_clean_mass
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
    (inner : Fin N)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B) :
    NativePackedPlaneFixedCleanMass P (a (level (Q.root inner)) ∘ R.select) inner := by
  intro τ hτ d hd hd₀ hInner hAd F hF hLens hInside T hT hTF
  exact compact_actual_fenced_clean_fixed_lens_native_mass_tendsto_zero
    g (Q.refineOriginal τ hτ) (R.refineOriginal τ hτ) hMax
    (hActual.refineOriginal hτ) hCut hNeg hPos inner hd hd₀ hInner hAd F hF hLens hInside
    (hτ.tendsto_atTop.eventually hData) (hτ.tendsto_atTop.eventually hB) hT hTF

/-- Every vacant band of the same actual compact ordered readout has
whole image control near its recorded outer mark. Original maximality
discharges the clean rings; all geometric inputs are precisely those
retained by the actual ordered packet producer. -/
theorem compact_actual_ordered_plane_vacant_whole_mark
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
    (inner : Fin N)
    {m : ℕ} (w : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n,0 < w i n) (hw₀ : ∀ i,Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j,i < j → RadialBelow (w i) (w j))
    (hW0 : w 0 = fun n ↦ |P.scale inner n|)
    (hHierarchy :
      (¬ ∃ j,NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j,immediateNativeAncestor P inner j ∧
        ∃ U : ℝ,∀ᶠ n in atTop,w (Fin.last m) n ≤ U * |P.scale j n|)
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ),(∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (w i.castSucc) d → RadialBelow d (w i.succ) →
      ∀ j,RadialBelow (nativeRadialDistance P.center inner j
        (fun n ↦ |P.scale inner n|)) d ∨
        RadialBelow d (nativeRadialDistance P.center inner j
          (fun n ↦ |P.scale inner n|)))
    (hClear : let s := a (level (Q.root inner)) ∘ R.select
      ∀ᶠ n in atTop,ball (P.center inner n-(s n:ℂ)) (w (Fin.last m) n) ⊆ OpenC)
    (hData : CompactBubbleLocalDatum u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {x y : X} {F : InteriorNeckMiddleIndex m → Finset ℂ}
    (Rmark : NativeInteriorOrderedMarkReadout
      (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select))
      (fun n ↦ P.center inner n-((a (level (Q.root inner)) ∘ R.select) n:ℂ))
      w univ x y F) :
    ∀ (k : Fin m) (U : Set X),U ∈ 𝓝 (Rmark.mark k.succ) →
      ∃ A₀ > 0,∃ b₀ > 0,∀ A ≥ A₀,∀ b ∈ Ioo (0 : ℝ) b₀,∀ᶠ n in atTop,
        MapsTo (fun z ↦ selectedBubbleWindowMap u P.subsequence
          (a (level (Q.root inner)) ∘ R.select) n (L z))
          (interiorNeckAnnulus
            (P.center inner n-((a (level (Q.root inner)) ∘ R.select) n:ℂ))
            (w k.castSucc n*A) (w k.succ n*b)) U := by
  let s := a (level (Q.root inner)) ∘ R.select
  have hc := (hActual.shapes.anchors.anchor inner).1
  have hMass := compact_actual_native_packed_plane_fixed_clean_mass
    g Q R hMax hActual hCut hNeg hPos inner hData hB
  refine compact_selected_ordered_plane_vacant_whole_mark
    hData hc w hw hw₀ hRadial hClear F Rmark ?_
  have hLe {i j : Fin (m+1)} (hij : i ≤ j) : ∀ᶠ n in atTop,w i n ≤ w j n := by
    rcases eq_or_lt_of_le hij with rfl | h
    · exact Eventually.of_forall fun _ ↦ le_rfl
    · filter_upwards [(hRadial i j h).eventually (Iio_mem_nhds one_pos)] with n hn
      exact ((div_lt_one (hw j n)).1 hn).le
  intro k
  have hOrd : k.castSucc < k.succ := by change k.val < k.val+1; omega
  have hLow : ∀ᶠ n in atTop,
      max |P.scale inner n| |P.scale inner n| ≤ (1 : ℝ)*w k.castSucc n := by
    filter_upwards [hLe (Fin.zero_le k.castSucc)] with n hn
    simpa only [max_self,one_mul,hW0] using hn
  have hHier := hHierarchy.imp id (fun ⟨j,hj,U,hU⟩ ↦
    show ∃ j,immediateNativeAncestor P inner j ∧
      ∃ U : ℝ,∀ᶠ n in atTop,w k.succ n ≤ U * |P.scale j n| from
    ⟨j,hj,U,by
      filter_upwards [hLe (Fin.le_last k.succ),hU] with n hn hm
      exact hn.trans hm⟩)
  have hClr : ∀ᶠ n in atTop,ball (P.center inner n-(s n:ℂ)) (w k.succ n) ⊆ OpenC := by
    filter_upwards [hClear,hLe (Fin.le_last k.succ)] with n hn hW z hz
    exact hn (ball_subset_ball hW hz)
  exact physical_packed_plane_original_clean_rings_of_native_clean_mass
    P s inner hMass (hw k.castSucc) (hw k.succ) (hRadial _ _ hOrd)
    (fun n ↦ abs_nonneg (P.scale inner n)) hLow hHier (hGap k) hClr

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_ordered_plane_vacant_whole_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_ordered_plane_vacant_whole_mark

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_native_packed_plane_fixed_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_native_packed_plane_fixed_clean_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_actual_ordered_plane_vacant_whole_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_actual_ordered_plane_vacant_whole_mark

module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMovingPlaneOccupiedUniform
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneVacantWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInternalNearestProbeGeometry
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.StripCompactnessRescaling

/-! Literal original probe limits from the retained plane packet.

The occupied case uses the actual old-chart alternatives and nearest
comparison with every direct child at the fixed parent attachment.
The vacant case uses the original clean-mass producer and the same
readout. Both conclusions retain the supplied strict probe clock. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

private theorem original_plane_selected_sample_eq
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (n : ℕ) (c z : ℂ) {d : ℝ} (hd : d ≠ 0) :
    selectedBubbleWindowMap u σ s n
      (L (planeRescale (c-(s n:ℂ)) d ((z-c)/(d:ℂ)))) =
      stripMap (u (σ n)).map (L z) := by
  have hRecover : planeRescale (c-(s n:ℂ)) d ((z-c)/(d:ℂ)) = z-(s n:ℂ) := by
    change c-(s n:ℂ)+d • ((z-c)/(d:ℂ)) = z-(s n:ℂ)
    rw [Complex.real_smul,mul_comm (d:ℂ),div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hd)]
    abel
  rw [hRecover,selectedBubbleWindowMap_eq]
  apply congrArg (stripMap (u (σ n)).map)
  have hReal : L (s n:ℂ) = (s n,0) := by
    simp only [Complex.equivRealProdCLM_apply,Complex.ofReal_re,Complex.ofReal_im]
  rw [map_sub,hReal,sub_add_cancel]

private theorem original_plane_nearest_probe_avoids_exceptions
    {P : PhysicalAffinePacking u δ N} {ι : Type}
    {roots : ι → NativeBubbleRootDatum form}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    {inner parent : Fin N} {qParent : ℂ}
    (hParent : forest.parent inner = some (parent,qParent))
    {sel : ℕ → ℕ} (hSel : StrictMono sel) {d : ℕ → ℝ} (hd : ∀ n,0 < d n)
    (points : Fin N → Option ℂ) (Z : Finset ℂ)
    (hSources : ∀ j, IntermediateLensOldChart (P.center inner ∘ sel) (P.center j ∘ sel)
      d (P.scale j ∘ sel) (P.attachment j) (points j))
    (hZ : ∀ z, z ∈ Z ↔ z = 0 ∨ ∃ j, points j = some z)
    (hInner : Tendsto (fun n ↦ P.scale inner (sel n)/d n) atTop (𝓝 0))
    (hParentRate : Tendsto (fun n ↦ d n/P.scale parent (sel n)) atTop (𝓝 0))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) {probe : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hProbe : Tendsto (fun n ↦
      (probe n-P.center inner (sel (τ n)))/(d (τ n):ℂ)) atTop (𝓝 v))
    (hClosest : ∀ j, forest.parent j = some (parent,qParent) → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (sel (τ n))) ≤
        dist (probe n) (P.center j (sel (τ n)))) :
    v ∉ Z := by
  intro hMem
  rcases (hZ v).1 hMem with hZero | ⟨j,hj⟩
  · exact hv hZero
  have hRole := (hSources j).refine hτ
  rw [hj] at hRole
  cases hRole with
  | intrusive _ hPoint hSmall =>
    exact hNearest.nearest_direct_child_probe_excludes_intrusive_lens_point
      hParent (hSel.comp hτ) (fun n ↦ hd (τ n))
      (hInner.comp hτ.tendsto_atTop) (hParentRate.comp hτ.tendsto_atTop)
      points (fun j _ ↦ (hSources j).refine hτ) hv hProbe hPoint hSmall hClosest

section Occupied

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A nonzero occupied probe nearest among all direct children at the
same parent attachment converges to the retained actual outer endpoint.
The finite exceptions are excluded from their actual old-chart sources;
no target-image or exception-minimality premise is added. -/
theorem native_packed_plane_nearest_occupied_probe_limit
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner parent : Fin N)
    {ι : Type} {roots : ι → NativeBubbleRootDatum form}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    {qParent : ℂ} (hParent : forest.parent inner = some (parent,qParent))
    (sel : ℕ → ℕ) (hSel : StrictMono sel)
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u
      (P.subsequence ∘ sel) (s ∘ sel) (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel) n)
      closedStrip K)
    {e : R2 × M → W} (he : Isometry e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    (hc : Tendsto (fun n ↦ P.center inner (sel n)-(s (sel n):ℂ)) atTop (𝓝 (LInv q)))
    {m : ℕ} (w : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n,0 < w i n) (hw₀ : ∀ i,Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j,i < j → RadialBelow (w i) (w j))
    (points : InteriorNeckMiddleIndex m → Fin N → Option ℂ)
    (Z : InteriorNeckMiddleIndex m → Finset ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart (P.center inner ∘ sel) (P.center j ∘ sel)
      (w i.1) (P.scale j ∘ sel) (P.attachment j) (points i j))
    (hZ : ∀ i z, z ∈ Z i ↔ z = 0 ∨ ∃ j, points i j = some z)
    (hInner : ∀ i : InteriorNeckMiddleIndex m,
      Tendsto (fun n ↦ P.scale inner (sel n)/w i.1 n) atTop (𝓝 0))
    (hAncestor : ∀ (i : InteriorNeckMiddleIndex m) j z, z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner (sel n)-P.center j (sel n))/
        (P.scale j (sel n):ℂ)) atTop (𝓝 z) →
      Tendsto (fun n ↦ P.scale inner (sel n)/P.scale j (sel n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ w i.1 n/P.scale j (sel n)) atTop (𝓝 0))
    (hSites : ∀ i, ∀ᶠ n in atTop, MapsTo L
      (ball (P.center inner (sel n)-(s (sel n):ℂ)) (w i n)) (openStrip ∩ ball q 1))
    (hMass : ∀ i T, IsCompact T → T ⊆ (Z i : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in T,(w i.1 n)^2*
        selectedShiftedBubbleDensity u (P.subsequence ∘ sel) (s ∘ sel) n
          (planeRescale (P.center inner (sel n)-(s (sel n):ℂ)) (w i.1 n) z))
        atTop (𝓝 0))
    {x y : M}
    (R : NativeInteriorOrderedMarkReadout
      (selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel))
      (fun n ↦ P.center inner (sel n)-(s (sel n):ℂ)) w K x y Z)
    (hMarks : ∀ i,R.mark i = x)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (k : InteriorNeckMiddleIndex m)
    {probe : ℕ → ℂ} {v : ℂ} (hv : v ≠ 0)
    (hProbe : Tendsto (fun n ↦
      (probe n-P.center inner (sel (τ n)))/(w k.1 (τ n):ℂ)) atTop (𝓝 v))
    (hClosest : ∀ j, forest.parent j = some (parent,qParent) → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (sel (τ n))) ≤
        dist (probe n) (P.center j (sel (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)))
      atTop (𝓝 x) := by
  have hSite := forest.parent_site hParent
  have hParentRate := hAncestor k parent qParent hSite.1
    (hSite.2.2.2.1.comp hSel.tendsto_atTop)
    (hSite.2.2.2.2.comp hSel.tendsto_atTop)
  have hvZ := original_plane_nearest_probe_avoids_exceptions forest hNearest hParent
    hSel (hw k.1) (points k) (Z k) (hSources k) (hZ k) (hInner k) hParentRate
    τ hτ hv hProbe hClosest
  have hClear : ∀ᶠ n in atTop,
      ball (P.center inner (sel n)-(s (sel n):ℂ)) (w (Fin.last m) n) ⊆ OpenC :=
    (hSites (Fin.last m)).mono fun _ hn z hz ↦ (hn hz).1
  have hUniform := cylindrical_selected_ordered_plane_ghosts_locally_uniform
    hω D' hK hData hConf he heS hc w hw hw₀ hRadial hClear Z R hMass k
  let ξ (n : ℕ) := (probe n-P.center inner (sel (τ n)))/(w k.1 (τ n):ℂ)
  have hξ : Tendsto ξ atTop (𝓝 v) := hProbe
  have hWithin : Tendsto ξ atTop (𝓝[(Z k : Set ℂ)ᶜ] v) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨hξ,hξ.eventually ((Z k).finite_toSet.isClosed.isOpen_compl.mem_nhds hvZ)⟩
  have hUniform' : TendstoLocallyUniformlyOn
      (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel) (τ n)
        (L (planeRescale (P.center inner (sel (τ n))-(s (sel (τ n)):ℂ))
          (w k.1 (τ n)) z)))
      (fun _ ↦ R.mark k.1) atTop (Z k : Set ℂ)ᶜ := by
    intro U hU z hz
    obtain ⟨V,hV,hEvent⟩ := hUniform U hU z hz
    exact ⟨V,hV,hτ.tendsto_atTop.eventually hEvent⟩
  have hLimit := hUniform'.tendsto_comp continuousWithinAt_const hvZ hWithin
  rw [hMarks k.1] at hLimit
  exact hLimit.congr fun n ↦ original_plane_selected_sample_eq
    (P.subsequence ∘ sel) (s ∘ sel) (τ n) (P.center inner (sel (τ n))) (probe n)
    (hw k.1 (τ n)).ne'

end Occupied

section Vacant

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- A strict vacant probe in the same original plane packet converges
to the same outer endpoint. Whole-annulus control is obtained from the
actual fixed-clean mass theorem; fixed cuts may have different eventual
thresholds, exactly as required by a single approaching probe. -/
theorem native_packed_plane_vacant_probe_limit
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner parent : Fin N)
    (hNear : immediateNativeAncestor P inner parent)
    (hMass : NativePackedPlaneFixedCleanMass P s inner)
    (sel : ℕ → ℕ) (hSel : StrictMono sel)
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u
      (P.subsequence ∘ sel) (s ∘ sel) (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel) n)
      closedStrip K)
    {e : R2 × M → W} (he : IsEmbedding e) (hei : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    (hc : Tendsto (fun n ↦ P.center inner (sel n)-(s (sel n):ℂ)) atTop (𝓝 (LInv q)))
    {m : ℕ} (w : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n,0 < w i n) (hw₀ : ∀ i,Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j,i < j → RadialBelow (w i) (w j))
    (hFirst : w 0 = fun n ↦ |P.scale inner (sel n)|)
    (hOuterCap : ∃ U : ℝ, ∀ᶠ n in atTop,w (Fin.last m) n ≤ U*|P.scale parent (sel n)|)
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ), (∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (w i.castSucc) d → RadialBelow d (w i.succ) →
      ∀ j, RadialBelow (nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j
        (fun n ↦ |P.scale inner (sel n)|)) d ∨
        RadialBelow d (nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j
          (fun n ↦ |P.scale inner (sel n)|)))
    (hSites : ∀ i, ∀ᶠ n in atTop, MapsTo L
      (ball (P.center inner (sel n)-(s (sel n):ℂ)) (w i n)) (openStrip ∩ ball q 1))
    {Z : InteriorNeckMiddleIndex m → Finset ℂ} {x y : M}
    (R : NativeInteriorOrderedMarkReadout
      (selectedBubbleWindowMap u (P.subsequence ∘ sel) (s ∘ sel))
      (fun n ↦ P.center inner (sel n)-(s (sel n):ℂ)) w K x y Z)
    (hMarks : ∀ i,R.mark i = x)
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (k : Fin m)
    {probe : ℕ → ℂ}
    (hPositive : ∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (sel (τ n))))
    (hInner : Tendsto (fun n ↦ w k.castSucc (τ n)/
      dist (probe n) (P.center inner (sel (τ n)))) atTop (𝓝 0))
    (hOuter : Tendsto (fun n ↦ dist (probe n) (P.center inner (sel (τ n)))/
      w k.succ (τ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)))
      atTop (𝓝 x) := by
  let P' := P.refineOriginal sel hSel
  have hFloor : ∀ᶠ n in atTop,|P'.scale inner n| ≤ (1:ℝ)*w 0 n :=
    Eventually.of_forall fun n ↦ by rw [hFirst,one_mul]; exact le_rfl
  have hHierarchy :
      (¬ ∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P' inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,w (Fin.last m) n ≤ U*|P'.scale j n| :=
    Or.inr ⟨parent,(immediateNativeAncestor_refineOriginal_iff P hSel inner parent).2 hNear,
      hOuterCap⟩
  have hWhole := physical_packed_plane_ordered_vacant_whole_mark_of_native_clean_mass
    hω D' P' (s ∘ sel) inner (hMass.refine hSel) hK hData hConf he hei hc
    w hw hw₀ hRadial hFirst (fun n ↦ abs_nonneg (P'.scale inner n)) hFloor
    hHierarchy hGap hSites R
  apply Filter.tendsto_def.2
  intro U hU
  have hUMark : U ∈ 𝓝 (R.mark k.succ) := by rw [hMarks]; exact hU
  obtain ⟨A₀,hA₀,b₀,hb₀,hControl⟩ := hWhole k U hUMark
  let A := A₀+1
  let b := b₀/2
  have hA : 0 < A := by dsimp [A]; linarith
  have hb : 0 < b := half_pos hb₀
  have hAbound : A₀ ≤ A := by dsimp [A]; linarith
  have hbbound : b ∈ Ioo (0:ℝ) b₀ := ⟨hb,by dsimp [b]; linarith⟩
  filter_upwards [hτ.tendsto_atTop.eventually (hControl A hAbound b hbbound),
    hPositive,hInner.eventually (Iio_mem_nhds (one_div_pos.2 hA)),
    hOuter.eventually (Iio_mem_nhds hb)] with n hIn hPos hI hO
  have hLow : w k.castSucc (τ n)*A ≤ dist (probe n) (P.center inner (sel (τ n))) := by
    have hh := (div_lt_div_iff₀ hPos hA).1 hI
    rw [one_mul] at hh
    exact hh.le
  have hHigh : dist (probe n) (P.center inner (sel (τ n))) ≤ w k.succ (τ n)*b := by
    have hh := (div_lt_iff₀ (hw k.succ (τ n))).1 hO
    exact (by simpa only [mul_comm] using hh.le)
  let ξ := probe n-(s (sel (τ n)):ℂ)
  have hNorm : ‖ξ-(P.center inner (sel (τ n))-(s (sel (τ n)):ℂ))‖ =
      dist (probe n) (P.center inner (sel (τ n))) := by
    rw [dist_eq_norm]
    congr 1
    dsimp [ξ]
    abel
  have hAnnulus : ξ ∈ interiorNeckAnnulus
      (P.center inner (sel (τ n))-(s (sel (τ n)):ℂ))
      (w k.castSucc (τ n)*A) (w k.succ (τ n)*b) := by
    change w k.castSucc (τ n)*A ≤ ‖ξ-_‖ ∧ ‖ξ-_‖ ≤ w k.succ (τ n)*b
    rw [hNorm]
    exact ⟨hLow,hHigh⟩
  have hValue := hIn hAnnulus
  have hReal : L (s (sel (τ n)):ℂ) = (s (sel (τ n)),0) := by
    simp only [Complex.equivRealProdCLM_apply,Complex.ofReal_re,Complex.ofReal_im]
  have hSource : L ξ+(s (sel (τ n)),0) = L (probe n) := by
    dsimp [ξ]
    rw [map_sub,hReal,sub_add_cancel]
  change stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)) ∈ U
  have hSubsequence : P'.subsequence (τ n) = P.subsequence (sel (τ n)) := rfl
  simpa only [selectedBubbleWindowMap_eq,Function.comp_apply,hSource,hSubsequence] using hValue

end Vacant
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_nearest_occupied_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_nearest_occupied_probe_limit

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_vacant_probe_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_vacant_probe_limit

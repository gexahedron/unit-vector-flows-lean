module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafPhysicalGeometry
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! Original plane junction probes outside the full growing circular cuts.

The exterior is the literal physical-radius inequality appearing in
the spherical excision theorem, including its seam. It supplies both
radial endpoint rates. The same retained packet then resolves every
occupied or vacant alternative on the initially supplied original clock. -/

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

private theorem tendsto_of_strict_refinement
    {X : Type*} [TopologicalSpace X] (f : ℕ → X) {x : X}
    (h : ∀ τ : ℕ → ℕ, StrictMono τ →
      ∃ ν : ℕ → ℕ, StrictMono ν ∧ Tendsto (f ∘ τ ∘ ν) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  by_contra hn
  obtain ⟨U,hU,hBad⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hn
  obtain ⟨τ,hτ,hAvoid⟩ := extraction_of_frequently_atTop hBad
  obtain ⟨ν,_,hLimit⟩ := h τ hτ
  obtain ⟨n,hn⟩ := (hLimit.eventually_mem hU).exists
  exact hAvoid (ν n) hn

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

/-- The full exterior of a growing physical circular cut, together with
the actual parent-coordinate limit, puts the probe strictly between the
child and parent scales. There are no deleted attachment holes in this
exterior, and the original signed parent coordinate is retained. -/
theorem original_plane_probe_endpoint_ratios_from_growing_cuts
    (P : PhysicalAffinePacking u δ N) {ι : Type}
    {roots : ι → NativeBubbleRootDatum form}
    (forest : MatchedNativeBubbleForest P roots)
    {child parent : Fin N} {qParent : ℂ}
    (hParent : forest.parent child = some (parent,qParent))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (rad : ℕ → ℝ) (hRad : Tendsto rad atTop atTop) (probe : ℕ → ℂ)
    (hAt : Tendsto (fun n ↦
      (probe n-P.center parent (σ n))/(P.scale parent (σ n):ℂ)) atTop (𝓝 qParent))
    (hOutside : ∀ᶠ n in atTop,rad n*|P.scale child (σ n)| ≤
      ContinuationLevelClass.interiorPhysicalRadius
        (P.center child (σ n)).re (P.center child (σ n)).im (L (probe n))) :
    (∀ᶠ n in atTop,0 < dist (probe n) (P.center child (σ n))) ∧
      Tendsto (fun n ↦ |P.scale child (σ n)|/
        dist (probe n) (P.center child (σ n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (probe n) (P.center child (σ n))/
        |P.scale parent (σ n)|) atTop (𝓝 0) := by
  have hChildPos : ∀ᶠ n in atTop,0 < |P.scale child (σ n)| := by
    filter_upwards [hσ.tendsto_atTop.eventually (P.scale_nonzero child)] with n hn
    exact abs_pos.2 hn
  have hRadPos : ∀ᶠ n in atTop,0 < rad n := hRad.eventually_gt_atTop 0
  have hBound : ∀ᶠ n in atTop,|P.scale child (σ n)| * rad n ≤
      dist (probe n) (P.center child (σ n)) := by
    filter_upwards [hOutside] with n hn
    simpa only [ContinuationLevelClass.interiorPhysicalRadius_eq_native_norm,
      dist_eq_norm,mul_comm] using hn
  have hPositive : ∀ᶠ n in atTop,0 < dist (probe n) (P.center child (σ n)) := by
    filter_upwards [hChildPos,hRadPos,hBound] with n hcn hrn hn
    exact (mul_pos hcn hrn).trans_le hn
  have hInner : Tendsto (fun n ↦ |P.scale child (σ n)|/
      dist (probe n) (P.center child (σ n))) atTop (𝓝 0) := by
    have hNonnegative : ∀ᶠ n in atTop,0 ≤ |P.scale child (σ n)|/
        dist (probe n) (P.center child (σ n)) :=
      Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) dist_nonneg
    have hUpper : ∀ᶠ n in atTop,|P.scale child (σ n)|/
        dist (probe n) (P.center child (σ n)) ≤ 1/rad n := by
      filter_upwards [hPositive,hRadPos,hBound] with n hpn hrn hn
      exact (div_le_div_iff₀ hpn hrn).2 (by simpa only [one_mul] using hn)
    refine squeeze_zero' hNonnegative hUpper ?_
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hRad
  refine ⟨hPositive,hInner,?_⟩
  have hCenter := (forest.parent_site hParent).2.2.2.1.comp hσ.tendsto_atTop
  have hDifference : Tendsto (fun n ↦
      (probe n-P.center child (σ n))/(P.scale parent (σ n):ℂ)) atTop (𝓝 (0:ℂ)) := by
    have h := hAt.sub hCenter
    rw [sub_self] at h
    refine h.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← sub_div]
    congr 1
    abel
  simpa only [norm_zero,norm_div,Complex.norm_real,Real.norm_eq_abs,dist_eq_norm] using
    hDifference.norm

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The same original plane packet controls every nearest probe whose
distance is strictly between its endpoint widths. The true-parent cap
is retained, so this also applies to the actual positive-height and
below-clearance plane packets. No new readout or radial ordering is
chosen; all intermediate selections disappear from the conclusion. -/
theorem native_packed_plane_nearest_probe_limit_of_endpoint_ratios
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner parent : Fin N)
    (hClean : NativePackedPlaneFixedCleanMass P s inner)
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
    {eAux : R2 × M → V} (heAux : IsEmbedding eAux)
    (heAuxI : IsImmersion IG 𝓘(ℝ,V) ∞ eAux)
    (hc : Tendsto (fun n ↦ P.center inner (sel n)-(s (sel n):ℂ)) atTop (𝓝 (LInv q)))
    {m : ℕ} (w : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n,0 < w i n) (hw₀ : ∀ i,Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j,i < j → RadialBelow (w i) (w j))
    (hFirst : w 0 = fun n ↦ |P.scale inner (sel n)|)
    (hOuterCap : ∃ U : ℝ, ∀ᶠ n in atTop,w (Fin.last m) n ≤ U*|P.scale parent (sel n)|)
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
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ), (∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (w i.castSucc) d → RadialBelow d (w i.succ) →
      ∀ j, RadialBelow (nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j
        (fun n ↦ |P.scale inner (sel n)|)) d ∨
        RadialBelow d (nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j
          (fun n ↦ |P.scale inner (sel n)|)))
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
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (probe : ℕ → ℂ)
    (hPositive : ∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (sel (τ n))))
    (hLow : RadialBelow (w 0 ∘ τ) (fun n ↦ dist (probe n) (P.center inner (sel (τ n)))))
    (hHigh : RadialBelow (fun n ↦ dist (probe n) (P.center inner (sel (τ n))))
      (w (Fin.last m) ∘ τ))
    (hClosest : ∀ j, forest.parent j = some (parent,qParent) → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (sel (τ n))) ≤
        dist (probe n) (P.center j (sel (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)))
      atTop (𝓝 x) := by
  let distance (n : ℕ) := dist (probe n) (P.center inner (sel (τ n)))
  have hNear : immediateNativeAncestor P inner parent := hNearest.nearest inner parent qParent hParent
  apply tendsto_of_strict_refinement
  intro ψ hψ
  obtain ⟨ν,hν,hCase⟩ := exists_strict_radial_probe_band_or_gap
    (fun j ↦ w j ∘ (τ ∘ ψ)) (distance ∘ ψ)
    (fun j ↦ Eventually.of_forall fun n ↦ hw j (τ (ψ n)))
    (hψ.tendsto_atTop.eventually hPositive)
    (hLow.comp hψ.tendsto_atTop) (hHigh.comp hψ.tendsto_atTop)
  rcases hCase with ⟨j,hj0,hjm,hComparable⟩ | ⟨j,hSmall,hLarge⟩
  · let σ := ψ ∘ ν
    have hσ : StrictMono σ := hψ.comp hν
    obtain ⟨χ,hχ,v,hv,hProbe⟩ := exists_strict_occupied_complex_probe_limit
      (probe ∘ σ) (P.center inner ∘ (sel ∘ (τ ∘ σ))) (w j ∘ (τ ∘ σ))
      (Eventually.of_forall fun n ↦ hw j (τ (σ n))) hComparable
    let nextSel := σ ∘ χ
    have hnextSel : StrictMono nextSel := hσ.comp hχ
    have hLimit := native_packed_plane_nearest_occupied_probe_limit
      hω D' P s inner parent forest hNearest hParent sel hSel hK hData hConf he heS hc
      w hw hw₀ hRadial points Z hSources hZ hInner hAncestor hSites hMass R hMarks
      (τ ∘ nextSel) (hτ.comp hnextSel) ⟨j,hj0,hjm⟩ hv hProbe
      (fun k hk ↦ hnextSel.tendsto_atTop.eventually (hClosest k hk))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
  · let nextSel := ψ ∘ ν
    have hnextSel : StrictMono nextSel := hψ.comp hν
    have hLimit := native_packed_plane_vacant_probe_limit
      hω D' P s inner parent hNear hClean sel hSel hK hData hConf heAux heAuxI hc
      w hw hw₀ hRadial hFirst hOuterCap hGap hSites R hMarks
      (τ ∘ nextSel) (hτ.comp hnextSel) j (hnextSel.tendsto_atTop.eventually hPositive) hSmall hLarge
    exact ⟨ν,hν,hLimit⟩


/-- Every original nearest plane probe outside the full growing child
cut converges to the same retained parent mark. The endpoint widths are
the actual absolute child and parent scales; no radial case, finite
exception, or subsequence is left as an additional conclusion. -/
theorem native_packed_plane_nearest_probe_limit_from_growing_cuts
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner parent : Fin N)
    (hClean : NativePackedPlaneFixedCleanMass P s inner)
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
    {eAux : R2 × M → V} (heAux : IsEmbedding eAux)
    (heAuxI : IsImmersion IG 𝓘(ℝ,V) ∞ eAux)
    (hc : Tendsto (fun n ↦ P.center inner (sel n)-(s (sel n):ℂ)) atTop (𝓝 (LInv q)))
    {m : ℕ} (w : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n,0 < w i n) (hw₀ : ∀ i,Tendsto (w i) atTop (𝓝 0))
    (hRadial : ∀ i j,i < j → RadialBelow (w i) (w j))
    (hFirst : w 0 = fun n ↦ |P.scale inner (sel n)|)
    (hLast : w (Fin.last m) = fun n ↦ |P.scale parent (sel n)|)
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
    (hGap : ∀ (i : Fin m) (d : ℕ → ℝ), (∀ᶠ n in atTop,d n ≠ 0) →
      RadialBelow (w i.castSucc) d → RadialBelow d (w i.succ) →
      ∀ j, RadialBelow (nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j
        (fun n ↦ |P.scale inner (sel n)|)) d ∨
        RadialBelow d (nativeRadialDistance (fun j ↦ P.center j ∘ sel) inner j
          (fun n ↦ |P.scale inner (sel n)|)))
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
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (probe : ℕ → ℂ) (rad : ℕ → ℝ) (hRad : Tendsto rad atTop atTop)
    (hAt : Tendsto (fun n ↦
      (probe n-P.center parent (sel (τ n)))/(P.scale parent (sel (τ n)):ℂ))
      atTop (𝓝 qParent))
    (hOutside : ∀ᶠ n in atTop,rad n*|P.scale inner (sel (τ n))| ≤
      ContinuationLevelClass.interiorPhysicalRadius
        (P.center inner (sel (τ n))).re (P.center inner (sel (τ n))).im (L (probe n)))
    (hClosest : ∀ j, forest.parent j = some (parent,qParent) → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (sel (τ n))) ≤
        dist (probe n) (P.center j (sel (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)))
      atTop (𝓝 x) := by
  let distance (n : ℕ) := dist (probe n) (P.center inner (sel (τ n)))
  have hRatios := original_plane_probe_endpoint_ratios_from_growing_cuts
    P forest hParent (sel ∘ τ) (hSel.comp hτ) rad hRad probe hAt hOutside
  have hPositive : ∀ᶠ n in atTop,0 < distance n := hRatios.1
  have hLow : RadialBelow (w 0 ∘ τ) distance := by
    rw [hFirst]
    exact hRatios.2.1
  have hHigh : RadialBelow distance (w (Fin.last m) ∘ τ) := by
    rw [hLast]
    exact hRatios.2.2
  have hOuterCap : ∃ U : ℝ, ∀ᶠ n in atTop,w (Fin.last m) n ≤ U*|P.scale parent (sel n)| := by
    refine ⟨1,Eventually.of_forall fun n ↦ ?_⟩
    rw [hLast,one_mul]
  exact native_packed_plane_nearest_probe_limit_of_endpoint_ratios
    hω D' P s inner parent hClean forest hNearest hParent sel hSel hK hData hConf
    he heS heAux heAuxI hc w hw hw₀ hRadial hFirst hOuterCap points Z hSources hZ
    hInner hAncestor hGap hSites hMass R hMarks τ hτ probe hPositive hLow hHigh hClosest

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_plane_probe_endpoint_ratios_from_growing_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_plane_probe_endpoint_ratios_from_growing_cuts

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_nearest_probe_limit_from_growing_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_nearest_probe_limit_from_growing_cuts

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_nearest_probe_limit_of_endpoint_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_packed_plane_nearest_probe_limit_of_endpoint_ratios

module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! Every occupied or vacant alternative of one original root plane packet
has the filled outer value, on the unchanged supplied probe clock. -/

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

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Both endpoint ratios hold on this same retained root packet; all internal refinements disappear from the conclusion. -/
theorem native_root_plane_nearest_probe_limit_of_endpoint_ratios
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (P : PhysicalAffinePacking u δ N) (s : ℕ → ℝ) (inner : Fin N)
    (hClean : NativePackedPlaneFixedCleanMass P s inner)
    {ι : Type} {roots : ι → NativeBubbleRootDatum form}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hRoot : forest.parent inner = none)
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
    (points : InteriorNeckMiddleIndex m → Fin N → Option ℂ)
    (Z : InteriorNeckMiddleIndex m → Finset ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart (P.center inner ∘ sel) (P.center j ∘ sel)
      (w i.1) (P.scale j ∘ sel) (P.attachment j) (points i j))
    (hZ : ∀ i z, z ∈ Z i ↔ z = 0 ∨ ∃ j, points i j = some z)
    (hInner : ∀ i : InteriorNeckMiddleIndex m,
      Tendsto (fun n ↦ P.scale inner (sel n)/w i.1 n) atTop (𝓝 0))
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
    (hClosest : ∀ j, forest.parent j = none → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (sel (τ n))) ≤
        dist (probe n) (P.center j (sel (τ n)))) :
    Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)))
      atTop (𝓝 x) := by
  let distance (n : ℕ) := dist (probe n) (P.center inner (sel (τ n)))
  have hNoAncestor := hNearest.no_ancestor inner hRoot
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
    have hLimit := native_root_plane_nearest_occupied_probe_limit
      hω D' P s inner forest hNearest hRoot sel hSel hK hData hConf he heS hc
      w hw hw₀ hRadial points Z hSources hZ hInner hSites hMass R hMarks
      (τ ∘ nextSel) (hτ.comp hnextSel) ⟨j,hj0,hjm⟩ hv hProbe
      (fun k hk ↦ hnextSel.tendsto_atTop.eventually (hClosest k hk))
    exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
  · let nextSel := ψ ∘ ν
    have hnextSel : StrictMono nextSel := hψ.comp hν
    have hLimit := native_root_plane_vacant_probe_limit
      hω D' P s inner hNoAncestor hClean sel hSel hK hData hConf heAux heAuxI hc
      w hw hw₀ hRadial hFirst hGap hSites R hMarks
      (τ ∘ nextSel) (hτ.comp hnextSel) j (hnextSel.tendsto_atTop.eventually hPositive) hSmall hLarge
    exact ⟨ν,hν,hLimit⟩


end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_root_plane_nearest_probe_limit_of_endpoint_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_root_plane_nearest_probe_limit_of_endpoint_ratios

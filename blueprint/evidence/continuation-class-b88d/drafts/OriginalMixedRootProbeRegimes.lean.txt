module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootReadoutPacket
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootWideProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundaryActual
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.StripCompactnessRescaling

/-! Below-clearance and above-clearance actual root probes. These
consumers retain the supplied middle value and clearance readout.
Every new plane or signed packet comes from the original maximal
packing; no bubble parent is assigned to a genuine root. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.NativeInterface.V2 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 850000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "HP" => boundaryHalfPlane
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => (Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ)

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {ι : Type} {D' : ι → ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {p : ι → R2} {lo hi K : ι → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

/-- A narrow root probe obtains a further strict original refinement
from the actual plane packet. The supplied clearance middle and literal
terminal child rays determine its endpoints. -/
theorem cylindrical_actual_mixed_root_narrow_nearest_probe_subsequence
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N)
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner))
      (K (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner)))
    (top : Bool) (hq : (p (Q.root inner)).2 = if top then 1 else 0)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (d : ℕ → ℝ) (hd : ∀ n,0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner (σ n)))
    (hSmall : Tendsto (fun n ↦ P.scale inner (σ n)/d n) atTop (𝓝 0))
    (F : Finset ℂ) (xRoot : Target) (hx : xRoot ∈ K (Q.root inner))
    (hUniform :
      let shift := a (level (Q.root inner)) ∘ R.select
      let q := p (Q.root inner)
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ σ) (shift ∘ σ) n
          (boundarySourceAffine top q
            (planeRescale (compactSignedNeckCenter top q
              (P.center inner (σ n)-(shift (σ n):ℂ))) (d n) z)))
        (fun _ ↦ xRoot) atTop (HP \ (F : Set ℂ)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hRoot : forest.parent inner = none)
    (child : ℝ → Target) (hCK : MapsTo child univ (K (Q.root inner)))
    (hY : (Q.terminal inner).payload.attachmentValue ∈ K (Q.root inner))
    (hChild : Tendsto child atTop (𝓝 (Q.terminal inner).payload.attachmentValue))
    (R₀ : ℝ)
    (hIn : ∀ t ≥ R₀,Tendsto (fun n ↦ selectedBubbleWindowMap u
      (P.subsequence ∘ σ) ((a (level (Q.root inner)) ∘ R.select) ∘ σ) n
      (L ((P.center inner (σ n)-(a (level (Q.root inner)) (R.select (σ n)):ℂ))+
        ((|P.scale inner (σ n)| * t:ℝ):ℂ)))) atTop (𝓝 (child t)))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (probe : ℕ → ℂ)
    (hPos : ∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (σ (τ n))))
    (hLow : RadialBelow (fun n ↦ |P.scale inner (σ (τ n))|)
      (fun n ↦ dist (probe n) (P.center inner (σ (τ n)))))
    (hHigh : RadialBelow (fun n ↦ dist (probe n) (P.center inner (σ (τ n)))) (d ∘ τ))
    (hClosest : ∀ j,forest.parent j = none → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (σ (τ n))) ≤
        dist (probe n) (P.center j (σ (τ n)))) :
    ∃ ν : ℕ → ℕ,StrictMono ν ∧
      Tendsto (fun n ↦ stripMap (u (P.subsequence (σ (τ (ν n))))).map
        (L (probe (ν n)))) atTop (𝓝 xRoot) := by
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let c n := P.center inner n-(shift n:ℂ)
  have hc : Tendsto c atTop (𝓝 (LInv q)) :=
    (actual.shapes.anchors.anchor inner).1
  have hClearLocal : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c (σ n)) := by
    filter_upwards [hClear] with n hn
    cases top <;> simpa [c,cylindricalSphereClearance] using hn
  let σ₀ := σ ∘ τ
  have hσ₀ : StrictMono σ₀ := hσ.comp hτ
  obtain ⟨ν,r₀,_midChild,hν,hr₀,_hMidK,_hMid,hNarrow,_hWide⟩ :=
    native_cylindrical_mixed_intermediary_rays u (P.subsequence ∘ σ₀) (shift ∘ σ₀)
      top hq (c ∘ σ₀) (hτ.tendsto_atTop.eventually hClearLocal)
      F A.compact hx (fun n ↦ A.confined (σ₀ n))
      (fun z hz ↦ (hUniform.tendsto_at (a := z) hz).comp hτ.tendsto_atTop)
  let ζ := τ ∘ ν
  have hζ : StrictMono ζ := hτ.comp hν
  let ξ := σ ∘ ζ
  have hξ : StrictMono ξ := hσ.comp hζ
  let Px := P.refineOriginal ξ hξ
  let dx := d ∘ ζ
  let ρ (n : ℕ) := dx n/4
  have hdx (n : ℕ) : 0 < dx n := hd (ζ n)
  have hdx₀ : Tendsto dx atTop (𝓝 0) := hd₀.comp hζ.tendsto_atTop
  have hClearX : ∀ᶠ n in atTop,dx n = cylindricalSphereClearance top (c (ξ n)) :=
    hζ.tendsto_atTop.eventually hClearLocal
  have hSmallX : Tendsto (fun n ↦ |Px.scale inner n|/dx n) atTop (𝓝 0) := by
    have hh := (hSmall.comp hζ.tendsto_atTop).abs
    rw [abs_zero] at hh
    exact hh.congr fun n ↦ by
      change |Px.scale inner n/dx n| = |Px.scale inner n|/dx n
      rw [abs_div,abs_of_pos (hdx n)]
  have hNoAncestor := hNearest.no_ancestor inner hRoot
  have hRootX : ¬∃ j,NativeAffineParent Px.center Px.scale Px.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hNoAncestor ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero
      (P.pair inner j) hξ hj⟩
  have hHierarchy :
      (¬ ∃ j,NativeAffineParent Px.center Px.scale Px.attachment inner j) ∨
      ∃ j,immediateNativeAncestor Px inner j ∧
        ∃ C : ℝ,∀ᶠ n in atTop,ρ n ≤ C*|Px.scale j n| := Or.inl hRootX
  have hRays : NativePackedPlaneInteriorRays
      (selectedBubbleWindowMap u Px.subsequence (shift ∘ ξ)) (c ∘ ξ)
      (fun n ↦ |Px.scale inner n|) ρ (K root) xRoot
      (Q.terminal inner).payload.attachmentValue :=
    ⟨fun _ ↦ xRoot,child,⟨hx,hY⟩,fun _ ↦ hx,fun t ↦ hCK (mem_univ t),
      tendsto_const_nhds,hChild,⟨r₀,hr₀,hNarrow⟩,
      ⟨R₀,fun t ht ↦ (hIn t ht).comp hζ.tendsto_atTop⟩⟩
  have hqC : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0:ℝ) 1
    rw [hq]
    cases top <;> simp
  have hMass := cylindrical_actual_packed_plane_fixed_clean_mass g Q R hMax actual inner
    A.compact A.confined A.graph hB hqC he.isEmbedding hei heg hegi A.smoothRead
    A.lowerLag A.upperLag A.lowerClosed A.upperClosed hClamp A.graph_first
    A.physicalRead A.trace_ball A.finish
  have hρ : ∀ᶠ n in atTop,0 < ρ n :=
    Eventually.of_forall fun n ↦ div_pos (hdx n) (by norm_num)
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [zero_div] using hdx₀.div_const (4:ℝ)
  have hε₀ : Tendsto (fun n ↦ |Px.scale inner n|) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ |P.scale inner (ξ n)|) atTop (𝓝 0)
    simpa only [abs_zero,Function.comp_def] using
      ((actual.shapes.anchors.anchor inner).2.comp hξ.tendsto_atTop).abs
  have hSep : RadialBelow (fun n ↦ |Px.scale inner n|) ρ := by
    have hh := hSmallX.const_mul (4:ℝ)
    rw [mul_zero] at hh
    refine hh.congr fun n ↦ ?_
    change 4*(|Px.scale inner n|/dx n) = |Px.scale inner n|/(dx n/4)
    rw [div_div_eq_mul_div,← mul_div_assoc,mul_comm (4:ℝ) |Px.scale inner n|]
  have hOpen : ∀ᶠ n in atTop,ball (c (ξ n)) (ρ n) ⊆ Complex.im ⁻¹' Ioo (0:ℝ) 1 := by
    have hD := cylindrical_clearance_ball_eventually_inside top hdx₀ hClearX
    filter_upwards [hD] with n hn
    exact (ball_subset_ball (show ρ n ≤ dx n from by dsimp [ρ]; linarith [hdx n])).trans hn
  let hEmb := cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  obtain ⟨α,m,w,points,Zp,hα,_hOriginal,_hm,hw,hw₀,hRadial,hFirst,hLast,
      hSources,hZp,_hTests,hInner,_hAncestor,hGap,hSites,hLensMass,Rmark,hMarks⟩ :=
    physical_packed_plane_original_readout_with_sources_of_native_clean_mass
      hΩ (D' root) Px (shift ∘ ξ) inner (hMass.refine hξ) A.compact
      (A.graph.refineOriginalForPackedPlane hξ) (fun n ↦ A.confined (ξ n))
      hEmb.isEmbedding hEmb.isImmersion (hc.comp hξ.tendsto_atTop) hρ hε₀ hρ₀
      hSep hHierarchy hOpen hRays
  let orig := ξ ∘ α
  let refineProbe := ν ∘ α
  have hOrig : StrictMono orig := hξ.comp hα
  have hRefine : StrictMono refineProbe := hν.comp hα
  have hFirst' : w 0 = fun n ↦ |P.scale inner (orig n)| := hFirst
  have hLow' : RadialBelow (w 0)
      (fun n ↦ dist (probe (refineProbe n)) (P.center inner (orig n))) := by
    rw [hFirst']
    exact hLow.comp hRefine.tendsto_atTop
  have hHigh' : RadialBelow
      (fun n ↦ dist (probe (refineProbe n)) (P.center inner (orig n))) (w (Fin.last m)) := by
    have hh := (hHigh.comp hRefine.tendsto_atTop).const_mul (4:ℝ)
    rw [mul_zero] at hh
    refine hh.congr fun n ↦ ?_
    rw [hLast]
    change 4*(dist (probe (refineProbe n)) (P.center inner (orig n))/dx (α n)) =
      dist (probe (refineProbe n)) (P.center inner (orig n))/(dx (α n)/4)
    rw [div_div_eq_mul_div,← mul_div_assoc,
      mul_comm (4:ℝ) (dist (probe (refineProbe n)) (P.center inner (orig n)))]
  have hLimit := native_root_plane_nearest_probe_limit_of_endpoint_ratios
    hΩ (D' root) P shift inner hMass forest hNearest hRoot orig hOrig A.compact
    (A.graph.refineOriginalForPackedPlane hOrig) (fun n ↦ A.confined (orig n))
    heg hegi.contMDiff hEmb.isEmbedding hEmb.isImmersion (hc.comp hOrig.tendsto_atTop)
    w hw hw₀ hRadial hFirst' points Zp hSources hZp hInner
    hGap hSites hLensMass Rmark hMarks id strictMono_id (probe ∘ refineProbe)
    (hRefine.tendsto_atTop.eventually hPos) hLow' hHigh'
    (fun j hj ↦ hRefine.tendsto_atTop.eventually (hClosest j hj))
  exact ⟨refineProbe,hRefine,hLimit⟩

/-- Above clearance, the original maximal packing supplies one wide
signed packet on a further strict clock. Its outer mark is the supplied
filled-level value, and nearest comparison still ranges over all roots. -/
theorem cylindrical_actual_mixed_root_wide_nearest_probe_subsequence
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N)
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner))
      (K (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner)))
    (top : Bool) (hq : (p (Q.root inner)).2 = if top then 1 else 0)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (d : ℕ → ℝ) (hd : ∀ n,0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner (σ n)))
    (hSmall : Tendsto (fun n ↦ P.scale inner (σ n)/d n) atTop (𝓝 0))
    (F : Finset ℂ) (xRoot : Target) (hx : xRoot ∈ K (Q.root inner))
    (hUniform :
      let shift := a (level (Q.root inner)) ∘ R.select
      let q := p (Q.root inner)
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u (P.subsequence ∘ σ) (shift ∘ σ) n
          (boundarySourceAffine top q
            (planeRescale (compactSignedNeckCenter top q
              (P.center inner (σ n)-(shift (σ n):ℂ))) (d n) z)))
        (fun _ ↦ xRoot) atTop (HP \ (F : Set ℂ)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hRoot : forest.parent inner = none)
    (ρ : ℕ → ℝ) (hρ : ∀ n,0 < ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hSep : RadialBelow d ρ)
    (hxTr : (A.gauge.symm (p (Q.root inner),xRoot)).2 ∈ range (A.edgeBrane top).embedding)
    (hOut : ∀ t ∈ Ioc (0:ℝ) 1,Tendsto (fun n ↦ selectedBubbleWindowMap u
      (P.subsequence ∘ σ) ((a (level (Q.root inner)) ∘ R.select) ∘ σ) n
      (boundarySourceAffine top (p (Q.root inner))
        (compactSignedNeckCenter top (p (Q.root inner))
          (P.center inner (σ n)-(a (level (Q.root inner)) (R.select (σ n)):ℂ))+
            ((ρ n*t:ℝ):ℂ)))) atTop (𝓝 xRoot))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (probe : ℕ → ℂ)
    (hStrip : ∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip)
    (hPos : ∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (σ (τ n))))
    (hLow : RadialBelow (d ∘ τ) (fun n ↦ dist (probe n) (P.center inner (σ (τ n)))))
    (hHigh : RadialBelow (fun n ↦ dist (probe n) (P.center inner (σ (τ n)))) (ρ ∘ τ))
    (hClosest : ∀ j,forest.parent j = none → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (σ (τ n))) ≤
        dist (probe n) (P.center j (σ (τ n)))) :
    ∃ ν : ℕ → ℕ,StrictMono ν ∧
      Tendsto (fun n ↦ stripMap (u (P.subsequence (σ (τ (ν n))))).map
        (L (probe (ν n)))) atTop (𝓝 xRoot) := by
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let c n := P.center inner n-(shift n:ℂ)
  have hc : Tendsto c atTop (𝓝 (LInv q)) :=
    (actual.shapes.anchors.anchor inner).1
  have hClearLocal : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c (σ n)) := by
    filter_upwards [hClear] with n hn
    cases top <;> simpa [c,cylindricalSphereClearance] using hn
  let σ₀ := σ ∘ τ
  have hσ₀ : StrictMono σ₀ := hσ.comp hτ
  obtain ⟨ν,_r₀,midChild,hν,_hr₀,hMidK,hMid,_hNarrow,hWide⟩ :=
    native_cylindrical_mixed_intermediary_rays u (P.subsequence ∘ σ₀) (shift ∘ σ₀)
      top hq (c ∘ σ₀) (hτ.tendsto_atTop.eventually hClearLocal)
      F A.compact hx (fun n ↦ A.confined (σ₀ n))
      (fun z hz ↦ (hUniform.tendsto_at (a := z) hz).comp hτ.tendsto_atTop)
  let ζ := τ ∘ ν
  have hζ : StrictMono ζ := hτ.comp hν
  let ξ := σ ∘ ζ
  have hξ : StrictMono ξ := hσ.comp hζ
  let Px := P.refineOriginal ξ hξ
  let dx := d ∘ ζ
  let ρx := ρ ∘ ζ
  have hdx (n : ℕ) : 0 < dx n := hd (ζ n)
  have hdx₀ : Tendsto dx atTop (𝓝 0) := hd₀.comp hζ.tendsto_atTop
  have hρx (n : ℕ) : 0 < ρx n := hρ (ζ n)
  have hρx₀ : Tendsto ρx atTop (𝓝 0) := hρ₀.comp hζ.tendsto_atTop
  have hSmallX : Tendsto (fun n ↦ Px.scale inner n/dx n) atTop (𝓝 0) :=
    hSmall.comp hζ.tendsto_atTop
  have hSepX : RadialBelow dx ρx := hSep.comp hζ.tendsto_atTop
  have hClearX : ∀ᶠ n in atTop,dx n = cylindricalSphereClearance top (Px.center inner n) :=
    hζ.tendsto_atTop.eventually hClear
  have hNoAncestor := hNearest.no_ancestor inner hRoot
  have hRootX : ¬∃ j,NativeAffineParent Px.center Px.scale Px.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hNoAncestor ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero
      (P.pair inner j) hξ hj⟩
  let Qx := Q.refineOriginal ξ hξ
  let Rx := R.refineOriginal ξ hξ
  let Gx := A.graph.refineOriginalForPackedPlane hξ
  let hConfX := fun n ↦ A.confined (ξ n)
  let hReadX := hξ.tendsto_atTop.eventually A.physicalRead
  let hTraceX := hξ.tendsto_atTop.eventually A.trace_ball
  let hTraceEdgeX := hξ.tendsto_atTop.eventually (A.trace_closed_edge top hq)
  have hqC : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0:ℝ) 1
    rw [hq]
    cases top <;> simp
  have hMass := original_moving_root_native_boundary_test_of_actual_maximality
    g Qx Rx hMax (actual.refineOriginal hξ) inner A.compact hConfX Gx hq
    (hξ.tendsto_atTop.eventually hB) hqC he.isEmbedding hei heg hegi A.smoothRead
    A.lowerLag A.upperLag A.lowerClosed A.upperClosed hClamp A.first (A.edgeLag top)
    (A.edgeClosed top) (A.edge_range top) hTraceEdgeX hReadX hTraceX A.finish
  obtain ⟨WBand,points,hSources,hF,α,hα,_hOriginal,Rmark,_hMarks⟩ :=
    cylindrical_mixed_wide_root_readout_with_sources_of_native_tests
      Px inner (shift ∘ ξ) hRootX top hq hdx hρx hdx₀ hρx₀ hClearX
      hSmallX hSepX (hc.comp hξ.tendsto_atTop)
      (D' root) A.gauge A.first A.horizontal A.vertical (A.edgeLag top) (A.edgeClosed top)
      A.compact hConfX Gx hTraceEdgeX hMass hx hx hxTr
      (parent := fun _ ↦ xRoot) (child := midChild) (fun _ _ ↦ hx) hMidK tendsto_const_nhds hMid
      (rParent := 1) (rChild := 1) one_pos
      (fun t ht ↦ (hOut t ⟨ht.1,ht.2.le⟩).comp hζ.tendsto_atTop)
      (fun t ht ↦ hWide t (zero_lt_one.trans_le ht))
  obtain ⟨ForestX,_hForestRoot,_hBubble,hParents,hRows⟩ :=
    hNearest.exists_original_refinement ξ hξ
  have hForestRootX : ForestX.parent inner = none := by
    rw [hParents]
    exact hRoot
  let refineProbe := ν ∘ (WBand.select ∘ α)
  have hRefine : StrictMono refineProbe := hν.comp (WBand.strict.comp hα)
  have hLow' : RadialBelow (WBand.width 0 ∘ α)
      (fun n ↦ dist (probe (refineProbe n)) (Px.center inner (WBand.select (α n)))) := by
    rw [WBand.first]
    exact hLow.comp hRefine.tendsto_atTop
  have hHigh' : RadialBelow
      (fun n ↦ dist (probe (refineProbe n)) (Px.center inner (WBand.select (α n))))
      (WBand.width (Fin.last WBand.m) ∘ α) := by
    rw [WBand.last]
    exact hHigh.comp hRefine.tendsto_atTop
  have hStripC : ∀ᶠ n in atTop,(probe ∘ refineProbe) n ∈ complexStrip := by
    filter_upwards [hRefine.tendsto_atTop.eventually hStrip] with n hn
    change (probe (refineProbe n)).im ∈ Icc (0 : ℝ) 1 at hn ⊢
    exact hn
  have hLimit := cylindrical_mixed_root_wide_nearest_probe_limit_of_endpoint_ratios
    Px inner (shift ∘ ξ) top hq hdx hClearX hSmallX
    (hc.comp hξ.tendsto_atTop) (D' root) A.gauge A.first A.horizontal A.vertical
    (A.edgeLag top) (A.edgeClosed top) A.compact hConfX Gx hTraceEdgeX hMass
    WBand points hSources hF α hα ForestX hRows hForestRootX Rmark (probe ∘ refineProbe)
    hStripC (hRefine.tendsto_atTop.eventually hPos)
    hLow' hHigh' (fun j hj ↦ by
      rw [hParents] at hj
      exact hRefine.tendsto_atTop.eventually (hClosest j hj))
  exact ⟨refineProbe,hRefine,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_root_narrow_nearest_probe_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_root_narrow_nearest_probe_subsequence

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_root_wide_nearest_probe_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_root_wide_nearest_probe_subsequence

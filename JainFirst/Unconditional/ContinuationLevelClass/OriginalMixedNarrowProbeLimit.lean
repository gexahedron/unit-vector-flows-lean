module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedClearanceParentMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalMixedNarrowChain
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroEndpoints
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroBands
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundaryActual
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorRefine
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! Original probes below the actual mixed clearance.

The supplied clearance readout already has the literal parent value.
Its clean ray generates the existing narrow plane packet, whose same
outer mark controls every nearest probe between child and clearance.
Only an internal strict refinement is returned for the eventual
original-clock junction contradiction; no new constant is selected. -/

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

/-- The actual narrow plane packet supplies a further original strict
refinement for a probe below clearance. The supplied middle readout is
kept as the parent mark; no small-image or additional mass hypothesis
is introduced. -/
theorem cylindrical_actual_mixed_narrow_nearest_probe_subsequence
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (inner parent : Fin N) {top : Bool}
    (hPlane : (actual.shapes.shape inner).edge = none)
    (hEdge : (actual.shapes.shape parent).edge = some top)
    {z : ℂ} (hz : z.im = 0)
    (hRoot : Q.root parent = Q.root inner)
    (Z : NativePackedMixedZeroSite P inner parent
      (a (level (Q.root inner)) ∘ R.select) (p (Q.root inner)) top z)
    (F : Finset ℂ) (hSigned : ∀ w, w ∈ F ↔ w ∈ HP ∧
      compactBoundaryPhysicalOffset top w+(if top then Complex.I else -Complex.I) ∈ Z.physical_excluded)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (hm : P.map parent z ∈ K (Q.root inner))
    (hUniform :
      let root := Q.root inner
      let shift := a (level root) ∘ R.select
      let q := p root
      TendstoLocallyUniformlyOn
        (fun n w ↦ selectedBubbleWindowMap u (P.subsequence ∘ (Z.select ∘ κ))
          (shift ∘ (Z.select ∘ κ)) n (boundarySourceAffine top q
            (planeRescale (compactSignedNeckCenter top q
              (P.center inner (Z.select (κ n))-(shift (Z.select (κ n)):ℂ)))
              (Z.clearance (Z.select (κ n))) w)))
        (fun _ ↦ P.map parent z) atTop (HP \ (F : Set ℂ)))
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner))
      (K (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))

    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hParent : forest.parent inner = some (parent,z))
    (τ : ℕ → ℕ) (hτ : StrictMono τ) (probe : ℕ → ℂ)
    (hPos : ∀ᶠ n in atTop,0 < dist (probe n) (P.center inner (Z.select (κ (τ n)))))
    (hLow : RadialBelow (fun n ↦ |P.scale inner (Z.select (κ (τ n)))|)
      (fun n ↦ dist (probe n) (P.center inner (Z.select (κ (τ n))))))
    (hHigh : RadialBelow
      (fun n ↦ dist (probe n) (P.center inner (Z.select (κ (τ n)))))
      (fun n ↦ Z.clearance (Z.select (κ (τ n)))))
    (hClosest : ∀ j,forest.parent j = some (parent,z) → ∀ᶠ n in atTop,
      dist (probe n) (P.center inner (Z.select (κ (τ n)))) ≤
        dist (probe n) (P.center j (Z.select (κ (τ n))))) :
    ∃ ν : ℕ → ℕ,StrictMono ν ∧
      Tendsto (fun n ↦ stripMap (u ((P.subsequence ∘ Z.select ∘ κ ∘ τ ∘ ν) n)).map
        (L (probe (ν n)))) atTop (𝓝 (P.map parent z)) := by
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let c n := P.center inner n-(shift n:ℂ)
  have hcEq (n : ℕ) : c n = Z.center n := by
    change P.center inner n-(shift n:ℂ) = _
    rw [Z.center_eq n]
    abel
  have hc : Tendsto c atTop (𝓝 (LInv q)) := Z.anchored.congr fun n ↦ (hcEq n).symm
  have hClear : ∀ᶠ n in atTop,Z.clearance n = cylindricalSphereClearance top (c n) := by
    simpa only [hcEq] using Z.literal_clearance
  have hSubset : (F : Set ℂ) ⊆ (Z.signed_excluded : Set ℂ) := by
    intro w hw
    by_contra hOff
    have hRaw := (hSigned w).1 hw
    exact Z.signed_off w ⟨hRaw.1,hOff⟩ hRaw.2
  have hVal : ∀ w ∈ HP \ (Z.signed_excluded : Set ℂ),
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ (Z.select ∘ κ))
        (shift ∘ (Z.select ∘ κ)) n (boundarySourceAffine top q
          (planeRescale (compactSignedNeckCenter top q (c (Z.select (κ n))))
            (Z.clearance (Z.select (κ n))) w))) atTop (𝓝 (P.map parent z)) := by
    intro w hw
    exact hUniform.tendsto_at ⟨hw.1,fun hF ↦ hw.2 (hSubset hF)⟩
  let σ₀ := Z.select ∘ (κ ∘ τ)
  have hσ₀ : StrictMono σ₀ := Z.strict.comp (hκ.comp hτ)
  obtain ⟨ν,r₀,_midChild,hν,hr₀,_hMidK,_hMid,hNarrow,_hWide⟩ :=
    native_cylindrical_mixed_intermediary_rays u (P.subsequence ∘ σ₀) (shift ∘ σ₀)
      top Z.side (c ∘ σ₀) (hσ₀.tendsto_atTop.eventually hClear)
      Z.signed_excluded A.compact hm (fun n ↦ A.confined (σ₀ n))
      (fun w hw ↦ (hVal w hw).comp hτ.tendsto_atTop)
  let ξ := σ₀ ∘ ν
  have hξ : StrictMono ξ := hσ₀.comp hν
  let Px := P.refineOriginal ξ hξ
  let d := Z.clearance ∘ ξ
  let ρ (n : ℕ) := d n/4
  have hd (n : ℕ) : 0 < d n := Z.clearance_pos (ξ n)
  have hd₀ : Tendsto d atTop (𝓝 0) := Z.clearance_zero.comp hξ.tendsto_atTop
  have hParentAbs (n : ℕ) : 0 < |Px.scale parent n| :=
    abs_pos.2 (Z.parent_nonzero (κ (τ (ν n))))
  have hClearX : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c (ξ n)) :=
    hξ.tendsto_atTop.eventually hClear
  have hSmall : Tendsto (fun n ↦ |Px.scale inner n|/d n) atTop (𝓝 0) := by
    have hh := (Z.sphere_lt_clearance.comp hξ.tendsto_atTop).abs
    rw [abs_zero] at hh
    exact hh.congr fun n ↦ by
      change |Px.scale inner n/d n| = |Px.scale inner n|/d n
      rw [abs_div,abs_of_pos (hd n)]
  have hSepParent : Tendsto (fun n ↦ d n/|Px.scale parent n|) atTop (𝓝 0) := by
    have hh := (Z.clearance_lt_parent.comp hξ.tendsto_atTop).abs
    rw [abs_zero] at hh
    exact hh.congr fun n ↦ by
      change |d n/Px.scale parent n| = d n/|Px.scale parent n|
      rw [abs_div,abs_of_pos (hd n)]
  have hCap : ∀ᶠ n in atTop,ρ n ≤ (1:ℝ)*|Px.scale parent n| := by
    filter_upwards [hSepParent.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have hLt : d n < |Px.scale parent n| := by
      simpa only [one_mul] using (div_lt_iff₀ (hParentAbs n)).1 hn
    change d n/4 ≤ 1*|Px.scale parent n|
    linarith [hd n]
  have hNear : immediateNativeAncestor P inner parent := hNearest.nearest inner parent z hParent
  have hNearX : immediateNativeAncestor Px inner parent :=
    (immediateNativeAncestor_refineOriginal_iff P hξ inner parent).2 hNear
  have hHierarchy :
      (¬ ∃ j,NativeAffineParent Px.center Px.scale Px.attachment inner j) ∨
      ∃ j,immediateNativeAncestor Px inner j ∧
        ∃ C : ℝ,∀ᶠ n in atTop,ρ n ≤ C*|Px.scale j n| :=
    Or.inr ⟨parent,hNearX,1,hCap⟩
  let childRay (t : ℝ) := P.map inner ((Z.child_orientation*t:ℝ):ℂ)
  obtain ⟨_hLabel,_hx,hY,_hPK,hCK,_hParent,hChild,_hOut,⟨rB,hIn⟩⟩ :=
    native_packed_mixed_zero_endpoints Q R actual hz hRoot hPlane hEdge Z (hκ.comp (hτ.comp hν))
  have hRays : NativePackedPlaneInteriorRays
      (selectedBubbleWindowMap u Px.subsequence (shift ∘ ξ)) (c ∘ ξ)
      (fun n ↦ |Px.scale inner n|) ρ (K root) (P.map parent z)
      (Q.terminal inner).payload.attachmentValue :=
    ⟨fun _ ↦ P.map parent z,childRay,⟨hm,hY⟩,fun _ ↦ hm,fun t ↦ hCK (mem_univ t),
      tendsto_const_nhds,hChild,⟨r₀,hr₀,hNarrow⟩,⟨rB,hIn⟩⟩
  have hqC : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0:ℝ) 1
    rw [Z.side]
    cases top <;> simp
  have hMass := cylindrical_actual_packed_plane_fixed_clean_mass g Q R hMax actual inner
    A.compact A.confined A.graph hB hqC he.isEmbedding hei heg hegi A.smoothRead
    A.lowerLag A.upperLag A.lowerClosed A.upperClosed hClamp A.graph_first
    A.physicalRead A.trace_ball A.finish
  have hρ : ∀ᶠ n in atTop,0 < ρ n :=
    Eventually.of_forall fun n ↦ div_pos (hd n) (by norm_num)
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    simpa only [zero_div] using hd₀.div_const (4:ℝ)
  have hε₀ : Tendsto (fun n ↦ |Px.scale inner n|) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ |P.scale inner (ξ n)|) atTop (𝓝 0)
    simpa only [abs_zero,Function.comp_def] using
      ((actual.shapes.anchors.anchor inner).2.comp hξ.tendsto_atTop).abs
  have hSep : RadialBelow (fun n ↦ |Px.scale inner n|) ρ := by
    have hh := hSmall.const_mul (4:ℝ)
    rw [mul_zero] at hh
    refine hh.congr fun n ↦ ?_
    change 4*(|Px.scale inner n|/d n) = |Px.scale inner n|/(d n/4)
    rw [div_div_eq_mul_div,← mul_div_assoc,mul_comm (4:ℝ) |Px.scale inner n|]
  have hOpen : ∀ᶠ n in atTop,ball (c (ξ n)) (ρ n) ⊆ Complex.im ⁻¹' Ioo (0:ℝ) 1 := by
    have hD := cylindrical_clearance_ball_eventually_inside top hd₀ hClearX
    filter_upwards [hD] with n hn
    exact (ball_subset_ball (show ρ n ≤ d n from by dsimp [ρ]; linarith [hd n])).trans hn
  let hEmb := cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  obtain ⟨α,m,w,points,Zp,hα,_hOriginal,_hm,hw,hw₀,hRadial,hFirst,hLast,
      hSources,hZp,_hTests,hInner,hAncestor,hGap,hSites,hLensMass,Rmark,hMarks⟩ :=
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
  have hOuterCap : ∃ U : ℝ,∀ᶠ n in atTop,w (Fin.last m) n ≤ U*|P.scale parent (orig n)| := by
    refine ⟨1,?_⟩
    rw [hLast]
    exact hα.tendsto_atTop.eventually hCap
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
    change 4*(dist (probe (refineProbe n)) (P.center inner (orig n))/d (α n)) =
      dist (probe (refineProbe n)) (P.center inner (orig n))/(d (α n)/4)
    rw [div_div_eq_mul_div,← mul_div_assoc,
      mul_comm (4:ℝ) (dist (probe (refineProbe n)) (P.center inner (orig n)))]
  have hLimit := native_packed_plane_nearest_probe_limit_of_endpoint_ratios
    hΩ (D' root) P shift inner parent hMass forest hNearest hParent orig hOrig A.compact
    (A.graph.refineOriginalForPackedPlane hOrig) (fun n ↦ A.confined (orig n))
    heg hegi.contMDiff hEmb.isEmbedding hEmb.isImmersion (hc.comp hOrig.tendsto_atTop)
    w hw hw₀ hRadial hFirst' hOuterCap points Zp hSources hZp hInner hAncestor
    hGap hSites hLensMass Rmark hMarks id strictMono_id (probe ∘ refineProbe)
    (hRefine.tendsto_atTop.eventually hPos) hLow' hHigh'
    (fun j hj ↦ hRefine.tendsto_atTop.eventually (hClosest j hj))
  exact ⟨refineProbe,hRefine,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_narrow_nearest_probe_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_narrow_nearest_probe_subsequence

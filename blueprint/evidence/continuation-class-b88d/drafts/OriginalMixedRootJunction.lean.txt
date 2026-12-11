module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootReadoutPacket
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootClearanceProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedRootProbeRegimes
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeRadialClassification
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedSupportReadback
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalMixedWideJunctionProbe
import all JainFirst.StripCompactnessRescaling

/-! The actual boundary-level sphere-root junction. One original
clearance readout is fixed before all probes. Narrow plane, comparable
clearance, wide signed and filled-level outer-annulus regimes converge
to its same literal filled-level value. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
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

/-- Every later nearest original probe outside the full growing
circle at a genuine boundary-level sphere root tends to the actual
filled-level value. No rate relative to the chosen outer width is
assumed; the retained outer annulus handles that regime. -/
theorem original_moving_boundary_sphere_root_junction_of_actual_maximality
    (g : FrozenPayloadRootGap D' p lo hi K) {P : PhysicalAffinePacking u g.η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ g level a N)
    (actual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N)
    (hPlane : (actual.shapes.shape inner).edge = none)
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (D' (Q.root inner)) (p (Q.root inner))
      (K (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner)))
    (top : Bool) (hq : (p (Q.root inner)).2 = if top then 1 else 0)
    {δ : ℝ} {Z : Finset R2} {v w : R2 → Target}
    (hW : NativeSelectedBubbleWindows u P.subsequence (a (level (Q.root inner)) ∘ R.select)
      δ (K (Q.root inner)) Z v)
    {lo' hi' : ℝ → Set Target}
    (hFill : NativePunctureRemovalOutcome (D' (Q.root inner)) lo' hi' (K (Q.root inner)) Z v w)
    (hqZ : p (Q.root inner) ∈ Z)
    (hxTr : (A.gauge.symm (p (Q.root inner),w (p (Q.root inner)))).2 ∈ range (A.edgeBrane top).embedding)
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    (he : Isometry e) (hei : IsImmersion Iret 𝓘(ℝ,Y) ∞ e)
    (heg : Isometry eG) (hegi : IsImmersion Ig 𝓘(ℝ,R2 × Y) ∞ eG)
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    {ρTree : Type} {roots : ρTree → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows forest)
    (hRoot : forest.parent inner = none) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ probe n-
          (a (level (Q.root inner)) (R.select (sel (τ n))):ℂ))
          atTop (𝓝 (LInv (p (Q.root inner)))) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,rad n*|P.scale inner (sel (τ n))| ≤
          ContinuationLevelClass.interiorPhysicalRadius
            (P.center inner (sel (τ n))).re (P.center inner (sel (τ n))).im (L (probe n))) →
        (∀ j,forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) (P.center inner (sel (τ n))) ≤
            dist (probe n) (P.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (w (p (Q.root inner)))) := by
  have hNoAncestor := hNearest.no_ancestor inner hRoot
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  obtain ⟨sel,d,ρ,hole,points,F₀,F,hSel,hOriginal,hd,hρ,hd₀,hρ₀,hε,_hε₀,
      _hNarrowSep,hSmall,hSep,hClear,_hBall,hCenter,_hHole,_hHole₀,hHoleRatio,
      hx,hOut,hAnnulus,hSources,hPhysical,hSigned,_hOld,hUniform,
      child,R₀,hCK,hY,hChild,hIn⟩ :=
    cylindrical_original_boundary_sphere_root_clearance_packet
      g Q R hMax actual inner hNoAncestor hPlane A top hq hW hFill hqZ hxTr
      hB he hei heg hegi hClamp
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro τ hτ probe rad hRad hAt hStrip hOutside hClosest
  let distance (n : ℕ) := dist (probe n) (P.center inner (sel (τ n)))
  have hScalePos : ∀ᶠ n in atTop,0 < |P.scale inner (sel (τ n))| :=
    Eventually.of_forall fun n ↦ hε (τ n)
  have hRadPos : ∀ᶠ n in atTop,0 < rad n := hRad.eventually_gt_atTop 0
  have hBound : ∀ᶠ n in atTop,|P.scale inner (sel (τ n))| * rad n ≤ distance n := by
    filter_upwards [hOutside] with n hn
    simpa only [ContinuationLevelClass.interiorPhysicalRadius_eq_native_norm,
      distance,dist_eq_norm,mul_comm] using hn
  have hPositive : ∀ᶠ n in atTop,0 < distance n := by
    filter_upwards [hScalePos,hRadPos,hBound] with n hsn hrn hn
    exact (mul_pos hsn hrn).trans_le hn
  have hLow : RadialBelow (fun n ↦ |P.scale inner (sel (τ n))|) distance := by
    have hUpper : ∀ᶠ n in atTop,|P.scale inner (sel (τ n))|/distance n ≤ 1/rad n := by
      filter_upwards [hPositive,hRadPos,hBound] with n hpn hrn hn
      exact (div_le_div_iff₀ hpn hrn).2 (by simpa only [one_mul] using hn)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) dist_nonneg)
      hUpper ?_
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hRad
  let x (n : ℕ) := probe n-(shift (sel (τ n)):ℂ)
  have hxStrip : ∀ᶠ n in atTop,L (x n) ∈ Floer.closedStrip := by
    filter_upwards [hStrip] with n hn
    change (probe n).im ∈ Icc (0:ℝ) 1 at hn
    change (probe n-(shift (sel (τ n)):ℂ)).im ∈ Icc (0:ℝ) 1
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hn
  apply root_probe_limit_from_inner_and_outer
    (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n))) (w q)
    x (fun n ↦ P.center inner (sel (τ n))-(shift (sel (τ n)):ℂ)) (LInv q)
    (ρ ∘ τ) (hole ∘ τ) (fun n ↦ hρ (τ n))
    (hHoleRatio.comp hτ.tendsto_atTop) (hCenter.comp hτ.tendsto_atTop)
  · intro κ hκ hAway
    have hLimit := hAnnulus (τ ∘ κ) (hτ.comp hκ) (x ∘ κ)
      (hAt.comp hκ.tendsto_atTop) (hκ.tendsto_atTop.eventually hxStrip) hAway
    refine hLimit.congr fun n ↦ ?_
    apply congrArg (stripMap (u (P.subsequence (sel (τ (κ n))))).map)
    have hReal : L (shift (sel (τ (κ n))):ℂ) = (shift (sel (τ (κ n))),0) := by
      ext <;> simp only [Complex.equivRealProdCLM_apply,Complex.ofReal_re,Complex.ofReal_im]
    change L (probe (κ n)-(shift (sel (τ (κ n))):ℂ))+
      (shift (sel (τ (κ n))),0) = L (probe (κ n))
    rw [map_sub,hReal,sub_add_cancel]
  · intro κ hκ hHighLocal
    have hHigh : RadialBelow
        (fun n ↦ dist (probe (κ n)) (P.center inner (sel (τ (κ n)))))
        (ρ ∘ τ ∘ κ) := by
      change Tendsto (fun n ↦
        dist (probe (κ n)) (P.center inner (sel (τ (κ n)))) / ρ (τ (κ n)))
        atTop (𝓝 0)
      simpa only [x,Function.comp_def,dist_sub_right] using hHighLocal
    let distance' (n : ℕ) := dist (probe (κ n)) (P.center inner (sel (τ (κ n))))
    let clearance (n : ℕ) := d (τ (κ n))
    have hPos' : ∀ᶠ n in atTop,0 < distance' n := hκ.tendsto_atTop.eventually hPositive
    apply tendsto_of_strict_refinement
    intro ψ hψ
    let family (b : Bool) : ℕ → ℝ := if b then clearance ∘ ψ else distance' ∘ ψ
    have hFamily : ∀ b,∀ᶠ n in atTop,0 < family b n := by
      intro b
      cases b
      · exact hψ.tendsto_atTop.eventually hPos'
      · exact Eventually.of_forall fun n ↦ hd (τ (κ (ψ n)))
    obtain ⟨ν,hν,hAll⟩ := exists_common_finite_radial_subsequence family hFamily
    let nextSel := ψ ∘ ν
    have hnextSel : StrictMono nextSel := hψ.comp hν
    let μ := κ ∘ nextSel
    have hμ : StrictMono μ := hκ.comp hnextSel
    have hCase : RadialTrichotomy (distance' ∘ nextSel) (clearance ∘ nextSel) := hAll false true
    rcases hCase with hBelow | hComp | hAbove
    · obtain ⟨χ,hχ,hLimit⟩ :=
        cylindrical_actual_mixed_root_narrow_nearest_probe_subsequence
          g Q R hMax actual inner A top hq sel hSel d hd hd₀ hClear hSmall
          F (w q) hx hUniform hB he hei heg hegi hClamp forest hNearest hRoot
          child hCK hY hChild R₀ hIn
          (τ ∘ μ) (hτ.comp hμ) (probe ∘ μ)
          (hμ.tendsto_atTop.eventually hPositive) (hLow.comp hμ.tendsto_atTop) hBelow
          (fun j hj ↦ hμ.tendsto_atTop.eventually (hClosest j hj))
      exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
    · obtain ⟨χ,hχ,v,hv,hProbe⟩ := exists_strict_occupied_complex_probe_limit
        (probe ∘ μ) (P.center inner ∘ (sel ∘ (τ ∘ μ))) (clearance ∘ nextSel)
        (Eventually.of_forall fun n ↦ hd (τ (μ n))) hComp
      let refineProbe := μ ∘ χ
      have hRefine : StrictMono refineProbe := hμ.comp hχ
      have hLimit := original_mixed_root_clearance_nearest_probe_limit
        P inner forest hNearest hRoot sel hSel shift top hq d hd hClear hSmall
        points F₀ F hSources hPhysical hSigned (w q) hUniform
        (τ ∘ refineProbe) (hτ.comp hRefine) hv
        (hRefine.tendsto_atTop.eventually hStrip) hProbe
        (fun j hj ↦ hRefine.tendsto_atTop.eventually (hClosest j hj))
      exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩
    · obtain ⟨χ,hχ,hLimit⟩ :=
        cylindrical_actual_mixed_root_wide_nearest_probe_subsequence
          g Q R hMax actual inner A top hq sel hSel d hd hd₀ hClear hSmall
          F (w q) hx hUniform hB he hei heg hegi hClamp forest hNearest hRoot
          ρ hρ hρ₀ hSep hxTr hOut
          (τ ∘ μ) (hτ.comp hμ) (probe ∘ μ)
          (hμ.tendsto_atTop.eventually hStrip) (hμ.tendsto_atTop.eventually hPositive)
          hAbove (hHigh.comp hnextSel.tendsto_atTop)
          (fun j hj ↦ hμ.tendsto_atTop.eventually (hClosest j hj))
      exact ⟨ν ∘ χ,hν.comp hχ,hLimit⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_moving_boundary_sphere_root_junction_of_actual_maximality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_moving_boundary_sphere_root_junction_of_actual_maximality

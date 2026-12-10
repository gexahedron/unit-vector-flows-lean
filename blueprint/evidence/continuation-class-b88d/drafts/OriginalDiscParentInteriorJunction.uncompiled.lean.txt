module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedInteriorDisc
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! Original plane-child probes at an interior attachment of a disc parent.

The actual positive-height parent ray fixes the outer width to a positive
fraction of the original parent scale. Original maximality supplies the
clean-mass packet once. Every subsequent nearest probe outside the full
spherical child cut converges to the same filled parent value. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction

/-- At a positive-height disc attachment, the actual plane rays and
original maximality choose one packet for every later nearest exterior
probe. The endpoint ratio core handles the genuine scaled-parent width;
no readout is selected again for an individual probe. -/
theorem cylindrical_actual_disc_parent_interior_junction_from_growing_cuts
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (inner outer : Fin N)
    (hPlane : (oldActual.shapes.shape inner).edge = none)
    {top : Bool} (hDisc : (oldActual.shapes.shape outer).edge = some top)
    (hK : IsCompact (K' (Q.root inner)))
    {gauge : Gauge}
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n)
      Floer.closedStrip (K' (Q.root inner)))
    (hData : SelectedBubbleGraphInput hω (D' (Q.root inner)) gauge u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (closedBall (p (Q.root inner)) 1) (K' (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {V₀ W₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    {e₀ : Target → V₀} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion Iret 𝓘(ℝ,V₀) ∞ e₀)
    {e : R2 × Target → W₀} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W₀) ∞ e)
    {read : W₀ → V₀} (hReadS : ContDiff ℝ 1 read)
    {F₀ H₀ B₀ F₁ H₁ B₁ : Type}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace B₀] [ChartedSpace H₀ B₀] [IsManifold I₀ ∞ B₀]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace B₁] [ChartedSpace H₁ B₁] [IsManifold I₁ ∞ B₁]
    {j₀ : B₀ → Target} {j₁ : B₁ → Target}
    (hLag₀ : (hω).IsLagrangianEmbedding I₀ j₀) (hLag₁ : (hω).IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph gauge u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1,
      let w := selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hω (D' (Q.root inner)) gauge (L (LInv (p (Q.root inner))))
      (K' (Q.root inner)) top (if top then range j₁ else range j₀) (if top then hi (Q.root inner) else lo (Q.root inner)))
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows Forest)
    {zParent : ℂ} (hParent : Forest.parent inner = some (outer,zParent))
    (hzParent : 0 < zParent.im) :
    ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦
          (probe n-P.center outer (sel (τ n)))/(P.scale outer (sel (τ n)):ℂ))
          atTop (𝓝 zParent) →
        (∀ᶠ n in atTop,rad n*|P.scale inner (sel (τ n))| ≤
          ContinuationLevelClass.interiorPhysicalRadius
            (P.center inner (sel (τ n))).re (P.center inner (sel (τ n))).im (L (probe n))) →
        (∀ j, Forest.parent j = some (outer,zParent) → ∀ᶠ n in atTop,
          dist (probe n) (P.center inner (sel (τ n))) ≤
            dist (probe n) (P.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (P.map outer zParent)) := by
  have hNear : immediateNativeAncestor P inner outer := hNearest.nearest inner outer zParent hParent
  have hAt := (Forest.parent_site hParent).2.2.2.1
  obtain ⟨_hRoot,_hzA,_hzD,ν,hν,_,hρ,hρ₀,hRatio,hClear,⟨hRays⟩⟩ :=
    physical_cylindrical_nearest_packed_interior_disc_native_rays Q R oldActual hOrder hUnique inner outer
      hNear hPlane hDisc hzParent hAt
  let Pν := P.refineOriginal ν hν
  let shift := a (level (Q.root inner)) ∘ R.select
  let c (n : ℕ) := P.center inner n-(shift n:ℂ)
  let ρ (n : ℕ) := (zParent.im/4)*|Pν.scale outer n|
  have hc : Tendsto c atTop (𝓝 (LInv (p (Q.root inner)))) :=
    (oldActual.shapes.anchors.anchor inner).1
  have hcν : Tendsto (c ∘ ν) atTop (𝓝 (LInv (p (Q.root inner)))) :=
    hc.comp hν.tendsto_atTop
  have hq : p (Q.root inner) ∈ Floer.closedStrip := by
    have hClosed : IsClosed (Complex.im ⁻¹' Icc (0:ℝ) 1) :=
      isClosed_Icc.preimage Complex.continuous_im
    have hx : LInv (p (Q.root inner)) ∈ Complex.im ⁻¹' Icc (0:ℝ) 1 := by
      apply hClosed.mem_of_tendsto hcν
      filter_upwards [hρ,hClear] with n hn hm
      exact Ioo_subset_Icc_self (hm (mem_ball_self hn))
    have hqEq : L (LInv (p (Q.root inner))) = p (Q.root inner) :=
      Complex.equivRealProdCLM.apply_symm_apply _
    rw [← hqEq]
    exact hx
  have hMass := cylindrical_actual_packed_plane_fixed_clean_mass gap Q R hMax oldActual inner
    hK hConf hData hB hq he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁ hClamp
    hFirst hRead hTrace hFinish
  have hε₀ : Tendsto (fun n ↦ |Pν.scale inner n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using ((oldActual.refineOriginal hν).shapes.anchors.anchor inner).2.abs
  have hHier :
      (¬ ∃ j,NativeAffineParent Pν.center Pν.scale Pν.attachment inner j) ∨
      ∃ j, immediateNativeAncestor Pν inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,ρ n ≤ U*|Pν.scale j n| :=
    Or.inr ⟨outer,(immediateNativeAncestor_refineOriginal_iff P hν inner outer).2 hNear,
      zParent.im/4,Eventually.of_forall fun _ ↦ le_rfl⟩
  let hEmb := cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  obtain ⟨sel,m,w,points,Z,hSel,hOrig,_hm,hw,hw₀,hRadial,hW0,hWLast,
      hSources,hZ,_hTests,hInner,hAncestor,hGap,hSites,hLensMass,Rmark,hMarks⟩ :=
    physical_packed_plane_original_readout_with_sources_of_native_clean_mass
      hΩ (D' (Q.root inner)) Pν (shift ∘ ν) inner (hMass.refine hν) hK
      (hData.refineOriginalForPackedPlane hν) (fun n ↦ hConf (ν n))
      hEmb.isEmbedding hEmb.isImmersion hcν hρ hε₀ hρ₀ hRatio hHier hClear hRays
  let orig := ν ∘ sel
  have hOrigSel : StrictMono orig := hν.comp hSel
  have hWFirst : w 0 = fun n ↦ |P.scale inner (orig n)| := hW0
  have hWLast' : w (Fin.last m) = fun n ↦ (zParent.im/4)*|P.scale outer (orig n)| := hWLast
  refine ⟨orig,hOrigSel,hOrig,?_⟩
  intro τ hτ probe rad hRad hProbe hOutside hClosest
  have hRatios := original_plane_probe_endpoint_ratios_from_growing_cuts
    P Forest hParent (orig ∘ τ) (hOrigSel.comp hτ) rad hRad probe hProbe hOutside
  have hLow : RadialBelow (w 0 ∘ τ)
      (fun n ↦ dist (probe n) (P.center inner (orig (τ n)))) := by
    rw [hWFirst]
    exact hRatios.2.1
  have hHigh : RadialBelow
      (fun n ↦ dist (probe n) (P.center inner (orig (τ n)))) (w (Fin.last m) ∘ τ) := by
    have hh := hRatios.2.2.div_const (zParent.im/4)
    rw [zero_div] at hh
    rw [hWLast']
    change Tendsto (fun n ↦
      dist (probe n) (P.center inner (orig (τ n))) /
        ((zParent.im/4)*|P.scale outer (orig (τ n))|)) atTop (𝓝 0)
    simpa only [Function.comp_apply,div_div,mul_comm (zParent.im/4)] using hh
  have hOuterCap : ∃ U : ℝ, ∀ᶠ n in atTop,w (Fin.last m) n ≤ U*|P.scale outer (orig n)| := by
    refine ⟨zParent.im/4,Eventually.of_forall fun n ↦ ?_⟩
    rw [hWLast']
  exact native_packed_plane_nearest_probe_limit_of_endpoint_ratios
    hΩ (D' (Q.root inner)) P shift inner outer hMass Forest hNearest hParent orig hOrigSel hK
    (hData.refineOriginalForPackedPlane hOrigSel) (fun n ↦ hConf (orig n))
    he he'.contMDiff hEmb.isEmbedding hEmb.isImmersion (hc.comp hOrigSel.tendsto_atTop)
    w hw hw₀ hRadial hWFirst hOuterCap points Z hSources hZ hInner hAncestor
    hGap hSites hLensMass Rmark hMarks τ hτ probe hRatios.1 hLow hHigh hClosest

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_parent_interior_junction_from_growing_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_parent_interior_junction_from_growing_cuts

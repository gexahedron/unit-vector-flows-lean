module

public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedOuterExtraction
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedOuterProbeTransfer

import all JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedSmallerExclusion

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualFiniteInterior
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalComparable
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckComparableSmallerNative
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensEventual
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualInterior

/-! Actual clean interior mixed tests: a bounded pass extracts the same terminal with all native jets and is excluded by actual-map maximality. An unbounded pass yields the exact smaller original charge, not yet another chart. -/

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

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "embedNative" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (embedNative : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))

local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

local notation "Punct" => ({0} : Set ℂ)ᶜ

/-- The actual outer signed compact tests vanish on a true old-clean
mixed gap. Both a nonconstant comparable disc and a strictly smaller
charged terminal would enlarge the same actual-map maximum. -/
theorem cylindrical_actual_mixed_outer_clean_fixed_mass_zero
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hAd : ∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0))
    (hK : IsCompact (K' (Q.root inner)))
    {gauge : Gauge}
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n)
      Floer.closedStrip (K' (Q.root inner)))
    (hData : SelectedBubbleGraphInput hω (D' (Q.root inner)) gauge u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (closedBall (p (Q.root inner)) 1) (K' (Q.root inner)))
    (excluded F : Finset ℂ) (hF : (F : Set ℂ) ⊆ HP)
    (hLens : ∀ T : Set ℂ, IsCompact T → Disjoint T (excluded : Set ℂ) → ∀ m : ℕ,
      ∀ᶠ n in atTop, Disjoint (physicalBubbleFootprint (P.center inner n) (d n) T)
        (oldNativeTrimUnion P.center P.scale P.domain P.attachment n m))
    {top : Bool} (hSide : (p (Q.root inner)).2 = if top then 1 else 0)
    {ℓ : ℂ} (hDrift : let shift := a (level (Q.root inner)) ∘ R.select
      let c (n : ℕ) := P.center inner n-(shift n:ℂ)
      Tendsto (fun n ↦ (cylindricalComparableCentre top shift c n-((shift n:ℂ)+c n))/(d n:ℂ))
        atTop (𝓝 ℓ))
    (hSignOff : ∀ site ∈ HP \ (F : Set ℂ), ℓ+((if top then -(1:ℝ) else 1):ℂ)*site ∉ excluded)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (hq : p (Q.root inner) ∈ Floer.closedStrip)
    {V₀ W₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    {e₀ : Target → V₀} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion Iret 𝓘(ℝ,V₀) ∞ e₀)
    {e : R2 × Target → W₀} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W₀) ∞ e)
    {read : W₀ → V₀} (hReadS : ContDiff ℝ 1 read)
    {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    {j₀ : N₀ → Target} {j₁ : N₁ → Target}
    (hLag₀ : (hω).IsLagrangianEmbedding I₀ j₀) (hLag₁ : (hω).IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ X : R2 × Target, (gauge X).1 = X.1)
    {Fₑ Hₑ Nₑ : Type}
    [NormedAddCommGroup Fₑ] [NormedSpace ℝ Fₑ] [FiniteDimensional ℝ Fₑ]
    [TopologicalSpace Hₑ] {Iₑ : ModelWithCorners ℝ Fₑ Hₑ} [Iₑ.Boundaryless]
    [TopologicalSpace Nₑ] [ChartedSpace Hₑ Nₑ] [IsManifold Iₑ ∞ Nₑ]
    {jₑ : Nₑ → Target} (hLagₑ : (hω).IsLagrangianEmbedding Iₑ jₑ) (hClosedₑ : IsClosed (range jₑ))
    (hLabelₑ : range jₑ = if top then range j₁ else range j₀)
    (hTraceₑ : ∀ᶠ n in atTop, ∀ z ∈ closedBall (p (Q.root inner)) 1, z.2 = (p (Q.root inner)).2 →
      (gauge.symm (z,selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n z)).2 ∈ range jₑ)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1,
      let w := selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hω (D' (Q.root inner)) gauge (L (LInv (p (Q.root inner))))
      (K' (Q.root inner)) top (if top then range j₁ else range j₀) (if top then hi (Q.root inner) else lo (Q.root inner)))
    {T : Set ℂ} (hT : IsCompact T) (hTP : T ⊆ HP \ (F : Set ℂ)) :
    let root := Q.root inner
    let shift := a (level root) ∘ R.select
    let c (n : ℕ) := P.center inner n-(shift n:ℂ)
    let cp (n : ℕ) := cylindricalComparableCentre top shift c n
    let rp (n : ℕ) := cylindricalComparableScale top d n
    (∀ᶠ n in atTop, physicalBubbleFootprint (cp n) (rp n) T ⊆ Floer.closedStrip) ∧
    Tendsto (fun n ↦ ∫ z in physicalBubbleFootprint (cp n) (rp n) T,
      continuationDensity D (u (P.subsequence n)).map z) atTop (𝓝 0) := by
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(shift n:ℂ)
  let c₀ (n : ℕ) := cylindricalSphereEdgeCentre top q (c n)
  let cp := cylindricalComparableCentre top shift c
  let rp := cylindricalComparableScale top d
  let A := boundarySourceAffine top q
  have hc : Tendsto c atTop (𝓝 (LInv q)) := (oldActual.shapes.anchors.anchor inner).1
  have hc₀ := cylindricalSphereEdgeCentre_tendsto top q hc
  have hc₀R (n : ℕ) : (c₀ n).im = 0 := cylindricalSphereEdgeCentre_im top q (c n)
  have hC (n : ℕ) : cp n = (shift n:ℂ)+LInv (A (c₀ n)) := by
    have h := cylindrical_mixed_edge_ray top q hSide (c n) (d n) 0
    rw [mul_zero,Complex.ofReal_zero,add_zero] at h
    change cylindricalComparableCentre top shift c n = (shift n:ℂ)+LInv (A (c₀ n))
    rw [show A (c₀ n) = L (boundaryAffine top (c n).re (d n) 0) from h.symm,
      ContinuousLinearEquiv.symm_apply_apply]
    cases top <;> simp [cylindricalComparableCentre,boundaryAffine]
  have hD (n : ℕ) : rp n = if top then -d n else d n := rfl
  have hFoot (n : ℕ) : originalNeckProbeFootprint A (shift n) (aff (c₀ n) (d n) '' T) =
      physicalBubbleFootprint (cp n) (rp n) T := by
    rw [hC,hD]
    exact compact_boundary_comparable_signed_footprint top q (c₀ n) (d n) (shift n) T
  have hInside := compact_comparable_affine_eventually_maps (ball_mem_nhds 0 one_pos) hc₀ hd hd₀ hT
  have hMaps : ∀ᶠ n in atTop,
      MapsTo A (aff (c₀ n) (d n) '' T) Floer.closedStrip := by
    filter_upwards [hInside] with n hn
    rintro _ ⟨z,hz,rfl⟩
    refine boundarySourceAffine_mem_strip top hSide le_rfl ⟨?_,hn hz⟩
    change 0 ≤ (aff (c₀ n) (d n) z).im
    simpa only [StableExtraction.planeRescale,Complex.add_im,hc₀R,zero_add,Complex.smul_im,smul_eq_mul]
      using mul_nonneg (hd n).le (hTP hz).1
  have hFootS : ∀ᶠ n in atTop, physicalBubbleFootprint (cp n) (rp n) T ⊆ Floer.closedStrip :=
    hMaps.mono fun n hn ↦ hFoot n ▸ originalNeckProbeFootprint_subset (shift n) hn
  refine ⟨hFootS,?_⟩
  let mass (n : ℕ) := ∫ z in physicalBubbleFootprint (cp n) (rp n) T,
    continuationDensity D (u (P.subsequence n)).map z
  change Tendsto mass atTop (𝓝 0)
  apply tendsto_order.2
  refine ⟨fun b hb ↦ hFootS.mono fun n hn ↦ hb.trans_le ?_,?_⟩
  · have hM : MeasurableSet (physicalBubbleFootprint (cp n) (rp n) T) :=
      (physicalBubbleFootprint_isCompact hT _ _).measurableSet
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards [ae_restrict_mem hM,ae_restrict_of_ae (Extraction.SmallEnergy.closedStrip_ae_le_openStrip hn)] with z hz hO
    exact (u (P.subsequence n)).density_nonneg (hO hz)
  intro δ hδ
  by_contra hNo
  obtain ⟨τ,hτ,hMass⟩ := extraction_of_frequently_atTop ((not_eventually.1 hNo).mono
    fun _ hn ↦ le_of_not_gt hn)
  have hτT := hτ.tendsto_atTop
  have hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in aff (c₀ (τ n)) (d (τ n)) '' T,
      selectedShiftedBubbleDensity u (P.subsequence ∘ τ) (shift ∘ τ) n (LInv (A z)) := by
    filter_upwards [hτT.eventually hMaps] with n hn
    have h := integral_original_neck_probe u P.subsequence shift (τ n)
      (measurePreserving_boundarySourceAffine top q) (measurableEmbedding_boundarySourceAffine top q) hn
    rw [hFoot] at h
    exact (hMass n).trans_eq h.symm
  have hFinishₑ : SelectedDiscClosure hω (D' root) gauge (L (LInv q)) (K' root) top
      (range jₑ) (if top then hi root else lo root) := by rw [hLabelₑ]; exact hFinish top
  rcases selected_boundary_comparable_actual_disc_or_smaller_charge hΩ
    (cylindrical_neck_euclidean_smoothEmbedding (edge := edge)) u (P.subsequence ∘ τ)
    (shift ∘ τ) (D' root) gauge top hSide hK (fun n ↦ hConf (τ n)) (mixed_selected_graphInput_refine hData hτ)
    hFirst hLagₑ hClosedₑ (hτT.eventually hTraceₑ) hFinishₑ
    (fun n ↦ hc₀R (τ n)) (hc₀.comp hτT) (fun n ↦ hd (τ n)) (hd₀.comp hτT) (hτT.eventually hB)
    F hF hT hTP
    hδ hCharge with hSmall | hComp
  · obtain ⟨η,hη,κ,site,y,r,hκ,hSite,_hy,hY,hr,hr₀,hCharge'⟩ := hSmall
    let ν := τ ∘ κ
    have hν : StrictMono ν := hτ.comp hκ
    have hνT := hν.tendsto_atTop
    let Qν := Q.refineOriginal ν hν
    let Rν := R.refineOriginal ν hν
    have hD' : Tendsto (fun n ↦ (LInv (A (c₀ (ν n)))-c (ν n))/(d (ν n):ℂ)) atTop (𝓝 ℓ) := by
      refine (hDrift.comp hνT).congr fun n ↦ ?_
      change (cp (ν n)-((shift (ν n):ℂ)+c (ν n)))/(d (ν n):ℂ) =
        (LInv (A (c₀ (ν n)))-c (ν n))/(d (ν n):ℂ)
      rw [hC,add_sub_add_left_eq_sub]
    obtain ⟨centre',hY',hCharge''⟩ :=
      signed_half_probe_is_original_ball_charge_at_exact_site u (P.subsequence ∘ ν) (shift ∘ ν)
        top q (fun n ↦ hd (ν n)) hr hD' hY hCharge'
    let site' := ℓ+((if top then -(1:ℝ) else 1):ℂ)*site
    have hSite' : site' ∉ excluded := hSignOff site hSite
    have hFirst' (n : ℕ) (z : ℂ) :
        (selectedWindowGaugedComplexGraph gauge u P.subsequence shift n z).1 = L z :=
      (hFirst _).symm.trans (congrArg Prod.fst (selectedWindowGaugedComplexGraph_recover gauge u P.subsequence shift n z))
    exact frozen_actual_no_cylindrical_smaller_of_original_shifted_charge hΩ gap Qν Rν hMax
      (oldActual.refineOriginal hν) inner (fun n ↦ hd (ν n)) (hd₀.comp hνT) excluded
      (fun U hU hUF k ↦ hνT.eventually (hLens U hU hUF k))
      gauge he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁ hq hK (fun n ↦ hConf (ν n))
      (mixed_selected_graphInput_refine hData hν) hClamp (fun n z ↦ hFirst' (ν n) z)
      (hνT.eventually hRead) (hνT.eventually hTrace) hFinish (hνT.eventually hB)
      hSite' hY' hr₀ hη hCharge''
  · obtain ⟨κ,hκ,C,hC',hScale',_,_,hFence,hShapeN,hActual,hAnch⟩ := hComp
    obtain ⟨hShape⟩ := hShapeN
    let ν := τ ∘ κ
    have hν : StrictMono ν := hτ.comp hκ
    have hνT := hν.tendsto_atTop
    let Qν := Q.refineOriginal ν hν
    let Rν := R.refineOriginal ν hν
    have hOffset : Tendsto (fun n ↦ (C.center n-(P.refineOriginal ν hν).center inner n)/
        (d (ν n):ℂ)) atTop (𝓝 ℓ) := by
      refine (hDrift.comp hνT).congr fun n ↦ ?_
      rw [hC']
      change (cp (ν n)-((shift (ν n):ℂ)+c (ν n)))/(d (ν n):ℂ) =
        ((shift (ν n):ℂ)+LInv (A (c₀ (ν n)))-P.center inner (ν n))/(d (ν n):ℂ)
      rw [hC]
      congr 1
      dsimp [c]
      abel
    have hScale : Tendsto (fun n ↦ C.scale n/d (ν n)) atTop
        (𝓝 (if top then -(1:ℝ) else 1)) := by
      apply tendsto_const_nhds.congr
      intro n
      rw [hScale']
      cases top
      · exact (div_self (hd (ν n)).ne').symm
      · change -(1:ℝ) = (-d (ν n))/d (ν n)
        rw [neg_div,div_self (hd (ν n)).ne']
    have hRat : (if top then -(1:ℝ) else 1) ≠ 0 := by cases top <;> norm_num
    have hAd' := fun j x hx hp hs ↦ intermediate_lens_ancestor_rates_refine_eventual
      inner P.scale_nonzero (P.pair inner) hAd hν j x hx hp hs
    exact FrozenPayloadActualMapPackingCardMaximal.no_adjacent_comparable_terminal gap Qν Rν hMax
      (oldActual.refineOriginal hν) inner (fun n ↦ hd (ν n)) (hInner.comp hνT) hAd'
      root C hFence hShape hActual hAnch hRat hOffset hScale

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_outer_clean_fixed_mass_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_outer_clean_fixed_mass_zero

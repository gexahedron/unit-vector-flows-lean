module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualFiniteInterior
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalComparable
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
local notation "aff" => StableExtraction.planeRescale

local notation "Punct" => ({0} : Set ℂ)ᶜ

/-- The bounded native comparable sphere has the actual original map
and therefore violates actual-map maximality on this adjacent scale. -/
theorem cylindrical_actual_interior_bounded_comparable_is_impossible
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
    (F : Finset ℂ)
    (hInside : ∀ U : Set ℂ, IsCompact U → U ⊆ (F : Set ℂ)ᶜ → ∀ᶠ n in atTop,
      MapsTo (aff (P.center inner n-(a (level (Q.root inner)) (R.select n) : ℂ)) (d n)) U SO)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {T : Set ℂ} (hT : IsCompact T) (hTP : T ⊆ (F : Set ℂ)ᶜ) {δ : ℝ} (hδ : 0 < δ)
    (hCharge : ∀ᶠ n in atTop, δ ≤ ∫ z in T, (d n)^2*
      selectedShiftedBubbleDensity u P.subsequence (a (level (Q.root inner)) ∘ R.select)
        n (aff (P.center inner n-(a (level (Q.root inner)) (R.select n) : ℂ)) (d n) z))
    (hBounds : ∀ U : Set ℂ, IsCompact U → U ⊆ (F : Set ℂ)ᶜ →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ U,
        ‖fderiv ℝ (en ∘ (fixedPhysicalGraph (selectedBubbleWindowMap u P.subsequence
          (a (level (Q.root inner)) ∘ R.select) n) ∘ L) ∘
          aff (P.center inner n-(a (level (Q.root inner)) (R.select n):ℂ)) (d n)) z‖ ≤ C) : False := by
  let root := Q.root inner
  let s := a (level root) ∘ R.select
  let c (n : ℕ) := P.center inner n-(s n:ℂ)
  let q := p root
  have hc : Tendsto c atTop (𝓝 (LInv q)) := (oldActual.shapes.anchors.anchor inner).1
  obtain ⟨κ,hκ,C,hC,hR,hS,_,_,_,hShapeN,hActual⟩ :=
    cylindrical_selected_finite_comparable_native_sphere u P.subsequence s (D' root) gauge (lo' := lo root) (hi' := hi root) hK hConf hData
      F hc hd hd₀ hInside hB hδ hT hTP hCharge hBounds
  obtain ⟨hShape⟩ := hShapeN
  let Qr := Q.refineOriginal κ hκ
  let Rr := R.refineOriginal κ hκ
  have hAd' := fun j x hx hp hs ↦ intermediate_lens_ancestor_rates_refine_eventual
    inner P.scale_nonzero (P.pair inner) hAd hκ j x hx hp hs
  have hFence : NativeAffineSourceFence C.center C.scale C.domain := by
    rw [hS]
    exact fun _ _ _ ↦ mem_univ _
  have hAnchor : NativeAffineRootAnchor (a (level (Qr.root inner)) ∘ Rr.select)
      C.center C.scale (p (Qr.root inner)) := by
    rw [hC,hR]
    exact native_signed_root_anchor none (a := s ∘ κ) (hc.comp hκ.tendsto_atTop)
      (hd₀.comp hκ.tendsto_atTop) (fun _ h ↦ by cases h)
  have hOff : Tendsto (fun n ↦ (C.center n-(P.refineOriginal κ hκ).center inner n)/
      (d (κ n) : ℂ)) atTop (𝓝 (0:ℂ)) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [hC]
    change (0:ℂ) = ((s (κ n):ℂ)+(P.center inner (κ n)-(s (κ n):ℂ))-P.center inner (κ n)) /
      (d (κ n):ℂ)
    rw [show (s (κ n):ℂ)+(P.center inner (κ n)-(s (κ n):ℂ))-P.center inner (κ n)=0 by abel,
      zero_div]
  have hScale : Tendsto (fun n ↦ C.scale n/d (κ n)) atTop (𝓝 (1:ℝ)) := by
    rw [hR]
    exact tendsto_const_nhds.congr fun n ↦ (div_self (hd (κ n)).ne').symm
  exact FrozenPayloadActualMapPackingCardMaximal.no_adjacent_comparable_terminal
    gap Qr Rr hMax (oldActual.refineOriginal hκ) inner (fun n ↦ hd (κ n))
    (hInner.comp hκ.tendsto_atTop) hAd' (Qr.root inner) C hFence hShape hActual hAnchor
    one_ne_zero hOff hScale

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_interior_bounded_comparable_is_impossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_interior_bounded_comparable_is_impossible

module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryDispatch
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualAnchored
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximalResidualFenceSeeds
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryFootprint

/-! A nonconstant mixed comparable candidate cannot repeat a packed
chart. Its original source fence and literal level anchor are derived. -/

@[expose] public noncomputable section

open Complex ENNReal Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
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

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

/-- The signed comparable chart has the original source fence and is
anchored at the literal filled level root, after removing exactly the
retained level shift. -/
theorem cylindrical_comparable_disc_fence_and_anchor
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {σ : ℕ → ℕ} {shift : ℕ → ℝ}
    {D' : ContinuationData Ω} {top : Bool} {q : R2} {lo' hi' K' : Set Target}
    {c : ℕ → ℂ} {d : ℕ → ℝ} {Z : Finset ℂ} {v : ℂ → Target} {B : ℝ}
    (C : CylindricalComparableDiscCandidate u σ shift D' top q lo' hi' K' c d Z v B)
    (hq : q.2 = if top then 1 else 0) (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0)) :
    NativeAffineSourceFence C.chart.center C.chart.scale C.chart.domain ∧
      NativeAffineRootAnchor shift C.chart.center C.chart.scale q := by
  rw [C.physical_centre,C.physical_scale,C.domain]
  have hFence := native_signed_root_source_fence (some top) (a := shift) (c := c) hd
  have hAnchor := native_signed_root_anchor (some top) (a := shift) hc hd₀
    (fun b h ↦ by cases h; exact hq)
  have hC : cylindricalComparableCentre top shift c =
      (fun n ↦ compactRootPhysicalCenter (some top) (shift n) (c n)) := by
    funext n
    cases top <;> simp [cylindricalComparableCentre,compactRootPhysicalCenter,
      compactRootLocalAnchor,descendantBoundaryAnchor]
  have hD : cylindricalComparableScale top d =
      (fun n ↦ compactRootSignedScale (some top) (d n)) := by
    funext n
    cases top <;> simp [cylindricalComparableScale,compactRootSignedScale]
  rw [hC,hD]
  exact ⟨hFence,hAnchor⟩

/-- In original physical coordinates, the comparable boundary
anchor differs normally from the actual sphere centre by signed
clearance. This is the exact bounded offset, not an arbitrary one. -/
theorem cylindrical_comparable_disc_offset
    (top : Bool) (shift : ℕ → ℝ) {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n)
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n)) :
    Tendsto (fun n ↦ (cylindricalComparableCentre top shift c n - ((shift n : ℂ) + c n)) /
      (d n : ℂ)) atTop (𝓝 (if top then Complex.I else -Complex.I)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hClear] with n hn
  symm
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (hd n).ne')).2
  cases top <;> apply Complex.ext <;>
    simp [cylindricalSphereClearance,cylindricalComparableCentre,Complex.mul_re,Complex.mul_im] at hn ⊢ <;>
    linarith

/-- The actual anchored maximal packing cannot omit a distinct
positive comparable disc at a certified adjacent scale. The generic
non-repeat obtains the true original residual charge; the cylindrical
consumer supplies the original centre, sign, source, and retained
level anchor instead of an arbitrary candidate witness. -/
theorem frozen_anchored_no_cylindrical_mixed_disc
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (g : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadAnchoredPackingCardMaximal Q₀ g level a N)
    (hAnchors : FrozenPayloadPackingNativeAnchors level a R)
    (sphere : Fin N) {top : Bool} (hq : (p (Q.root sphere)).2 = if top then 1 else 0)
    {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hCentre : P.center sphere = fun n ↦ (a (level (Q.root sphere)) (R.select n) : ℂ) + c n)
    (hc : Tendsto c atTop (𝓝 (LInv (p (Q.root sphere)))))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    (hInner : Tendsto (fun n ↦ P.scale sphere n/d n) atTop (𝓝 0))
    (hAdj : ∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center sphere n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale sphere n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0))
    {Z : Finset ℂ} {v : ℂ → Target} {B : ℝ}
    (C : CylindricalComparableDiscCandidate u P.subsequence (a (level (Q.root sphere)) ∘ R.select)
      (D' (Q.root sphere)) top (p (Q.root sphere)) (lo (Q.root sphere)) (hi (Q.root sphere))
      (K' (Q.root sphere)) c d Z v B) : False := by
  obtain ⟨hFence,hAnchor⟩ := cylindrical_comparable_disc_fence_and_anchor C hq hc hd hd₀
  have hOffset : Tendsto (fun n ↦ (C.chart.center n-P.center sphere n)/(d n : ℂ))
      atTop (𝓝 (if top then Complex.I else -Complex.I)) := by
    rw [C.physical_centre,hCentre]
    exact cylindrical_comparable_disc_offset top (a (level (Q.root sphere)) ∘ R.select) hd hClear
  have hScale : Tendsto (fun n ↦ C.chart.scale n/d n) atTop (𝓝 (if top then -(1:ℝ) else 1)) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [C.physical_scale]
    cases top
    · exact (div_self (hd n).ne').symm
    · change -(1:ℝ) = (-d n)/d n
      rw [neg_div,div_self (hd n).ne']
  have hRat : (if top then -(1:ℝ) else 1) ≠ 0 := by cases top <;> norm_num
  exact FrozenPayloadAnchoredPackingCardMaximal.no_adjacent_comparable_terminal g Q R hMax
    hAnchors sphere hd hInner hAdj (Q.root sphere) C.chart hFence hAnchor hRat hOffset hScale

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_disc_fence_and_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_disc_fence_and_anchor

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_disc_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_disc_offset

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_anchored_no_cylindrical_mixed_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_anchored_no_cylindrical_mixed_disc

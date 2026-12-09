module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryFootprint
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinementCharge

/-! The already chosen sphere collapses to the literal i in the true
comparable disc chart. Its native charge forces that exceptional point. -/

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

/-- Undo the actual original stage shift once. The young sphere centre
is exactly i at the signed comparable scale, for either edge. -/
theorem cylindrical_comparable_sphere_coordinate
    (top : Bool) (shift : ℕ → ℝ) {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n)
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n)) :
    Tendsto (fun n ↦ (((shift n : ℂ) + c n) - cylindricalComparableCentre top shift c n) /
      (cylindricalComparableScale top d n : ℂ)) atTop (𝓝 Complex.I) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hClear] with n hn
  have hNE : (cylindricalComparableScale top d n : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    cases top <;> simpa [cylindricalComparableScale] using (hd n).ne'
  symm
  apply (div_eq_iff hNE).2
  cases top <;> apply Complex.ext <;>
    simp [cylindricalSphereClearance,cylindricalComparableCentre,cylindricalComparableScale,
      Complex.mul_re,Complex.mul_im] at hn ⊢ <;> linarith

/-- The exact smaller sphere occupies a genuine exceptional point in the
comparable chart whenever its actual charged native test and the checked
off-exceptional smallness hold. No different sphere, chart, subsequence
or exceptional set is chosen. -/
theorem cylindrical_comparable_sphere_site_mem
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (top : Bool) {c : ℕ → ℂ} {d ε : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    (hRatio : Tendsto (fun n ↦ ε n/d n) atTop (𝓝 0))
    {Z : Finset ℂ} {A : Set ℂ} (hA : Bornology.IsBounded A) {η : ℝ}
    (hPay : ∀ᶠ n in atTop, η ≤ ∫ z in affineFootprint ((shift n : ℂ) + c n) (ε n) A,
      continuationBubbleComplexDensity (u (σ n)) z)
    (hSmall : ∀ z ∉ (Z : Set ℂ), ∃ δ > 0, ∀ᶠ n in atTop,
      (∫ w in ball z δ, affineDensityPullback (cylindricalComparableCentre top shift c n)
        (cylindricalComparableScale top d n) (continuationBubbleComplexDensity (u (σ n))) w) < η) :
    Complex.I ∈ Z := by
  by_contra hi
  obtain ⟨δ,hδ,hs⟩ := hSmall Complex.I hi
  have hNE (n : ℕ) : cylindricalComparableScale top d n ≠ 0 := by
    cases top <;> simpa [cylindricalComparableScale] using (hd n).ne'
  have hScale : Tendsto (fun n ↦ ε n/cylindricalComparableScale top d n) atTop (𝓝 0) := by
    cases top
    · exact hRatio
    · change Tendsto (fun n ↦ ε n/(-d n)) atTop (𝓝 0)
      simpa only [div_neg,neg_zero] using hRatio.neg
  have hCon := native_affine_child_attachment_is_concentration u σ hNE
    (cylindrical_comparable_sphere_coordinate top shift hd hClear) hScale hA hPay δ hδ
  obtain ⟨n,hn,hn'⟩ := (hs.and hCon).exists
  exact (not_lt_of_ge hn') hn

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_sphere_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_sphere_coordinate

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_sphere_site_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_sphere_site_mem

module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentRays

/-! The genuine outer affine parent supplies the anchor in the signed or
interior physical neck estimate after choosing its outer cutoff. -/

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

/-- A small positive outer cut exists for every threshold and maximal
allowed cut size. Use the continuous observation at the true filled
parent value, then follow the actual selected prelimit ray. -/
theorem exists_cylindrical_parent_neck_anchor
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    {observe : R2 × Target → CylindricalNeckAmbient edge} (hObs : Continuous observe)
    {q : R2} {x : Target} {source : ℕ → ℝ → R2} {parent : ℝ → Target} {B : ℝ} (hB : 0 < B)
    (hSource : ∀ t ∈ Ioo 0 B, Tendsto (fun n ↦ source n t) atTop (𝓝 q))
    (hPVal : ∀ t ∈ Ioo 0 B,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n (source n t)) atTop (𝓝 (parent t)))
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) {η : ℝ} (hη : 0 < η) :
    ∃ β ∈ Ioo 0 B, ∀ᶠ n in atTop,
      dist (observe (source n β,selectedBubbleWindowMap u σ shift n (source n β)))
        (observe (q,x)) < η := by
  have hNear := (hObs.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hParent)).eventually
    (ball_mem_nhds (observe (q,x)) hη)
  have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 B := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hB)] with t ht₀ htB
    exact ⟨ht₀,htB⟩
  obtain ⟨β,hβ,hNearβ⟩ := (hDom.and hNear).exists
  have h := (hObs.tendsto _).comp ((hSource β hβ).prodMk_nhds (hPVal β hβ))
  exact ⟨β,hβ,h.eventually (isOpen_ball.mem_nhds hNearβ)⟩

/-- The actual interior ray source collapses to the retained attachment
source point in its original real strip coordinates. -/
theorem cylindrical_interior_neck_ray_source
    {q : R2} {z : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 (LInv q))) (hρ : Tendsto ρ atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ L (z n + (ρ n*t : ℝ))) atTop (𝓝 q) := by
  have hR : Tendsto (fun n ↦ ρ n*t) atTop (𝓝 0) := by
    simpa only [zero_mul] using hρ.mul_const t
  have hC : Tendsto (fun n ↦ ((ρ n*t : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [ofReal_zero,Function.comp_def] using (continuous_ofReal.tendsto 0).comp hR
  simpa only [add_zero,Complex.equivRealProdCLM.apply_symm_apply,Function.comp_def] using
    (Complex.equivRealProdCLM.continuous.tendsto ((LInv q) + 0)).comp (hz.add hC)

/-- The signed boundary ray uses the exact original endpoint source
affine map, including the upper orientation-preserving half-turn. -/
theorem cylindrical_boundary_neck_ray_source
    (top : Bool) (q : R2) {z : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 0)) (hρ : Tendsto ρ atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ boundarySourceAffine top q (z n + (ρ n*t : ℝ))) atTop (𝓝 q) := by
  have hR : Tendsto (fun n ↦ ρ n*t) atTop (𝓝 0) := by
    simpa only [zero_mul] using hρ.mul_const t
  have hC : Tendsto (fun n ↦ ((ρ n*t : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [ofReal_zero,Function.comp_def] using (continuous_ofReal.tendsto 0).comp hR
  simpa only [add_zero,boundarySourceAffine_zero,Function.comp_def] using
    ((boundarySourceAffine_smooth top q).continuous.tendsto (0 + 0)).comp (hz.add hC)

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_parent_neck_anchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_parent_neck_anchor

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_interior_neck_ray_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_interior_neck_ray_source

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_boundary_neck_ray_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_boundary_neck_ray_source

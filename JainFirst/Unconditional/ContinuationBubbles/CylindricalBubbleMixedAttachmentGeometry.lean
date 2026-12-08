module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachment
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentAnchors
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentInterior

/-! Exact comparable-clearance coordinates for a young sphere approaching
one of the original cylindrical edges. -/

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

/-- The actual normal clearance in unscaled complex coordinates. -/
def cylindricalSphereClearance (top : Bool) (c : ℂ) : ℝ :=
  if top then 1-c.im else c.im

/-- The projected sphere centre in the signed edge chart, before any
rescaling. In the upper chart both original coordinates are reversed. -/
def cylindricalSphereEdgeCentre (top : Bool) (q : R2) (c : ℂ) : ℂ :=
  ((if top then q.1-c.re else c.re-q.1 : ℝ) : ℂ)

@[simp] theorem cylindricalSphereEdgeCentre_im (top : Bool) (q : R2) (c : ℂ) :
    (cylindricalSphereEdgeCentre top q c).im = 0 := by simp [cylindricalSphereEdgeCentre]

/-- The sphere projection's signed centre tends to the physical edge
base on the same original sequence. -/
theorem cylindricalSphereEdgeCentre_tendsto (top : Bool) (q : R2)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv q))) :
    Tendsto (fun n ↦ cylindricalSphereEdgeCentre top q (c n)) atTop (𝓝 0) := by
  have hr : Tendsto (fun n ↦ (c n).re) atTop (𝓝 q.1) := by
    simpa only [Function.comp_def,Complex.equivRealProdCLM_symm_apply,Complex.add_re,
      Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,add_zero] using (Complex.continuous_re.tendsto (LInv q)).comp hc
  cases top
  · have h : Tendsto (fun n ↦ (c n).re-q.1) atTop (𝓝 0) := by
      simpa only [sub_self] using hr.sub_const q.1
    simpa [Function.comp_def,cylindricalSphereEdgeCentre] using (Complex.continuous_ofReal.tendsto 0).comp h
  · have h : Tendsto (fun n ↦ q.1-(c n).re) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := q.1)).sub hr
    simpa [Function.comp_def,cylindricalSphereEdgeCentre] using (Complex.continuous_ofReal.tendsto 0).comp h

/-- The edge-centred inner half-annulus ray is literally the real ray
of the comparable chart. -/
theorem cylindrical_mixed_edge_ray (top : Bool) (q : R2)
    (hq : q.2 = if top then 1 else 0) (c : ℂ) (d t : ℝ) :
    L (boundaryAffine top c.re d (t : ℂ)) =
      boundarySourceAffine top q (cylindricalSphereEdgeCentre top q c + (d*t : ℝ)) := by
  cases top <;> apply Prod.ext <;>
    simp [boundaryAffine,boundarySourceAffine,boundarySourceLinear_apply,cylindricalSphereEdgeCentre,
      Complex.mul_re,Complex.mul_im,hq] <;> ring

/-- The sphere-centred outer annulus samples the same comparable chart
along a horizontal ray based at i; the upper chart uses -t. -/
theorem cylindrical_mixed_sphere_ray (top : Bool) (c : ℂ) (d t : ℝ)
    (hd : d = cylindricalSphereClearance top c) :
    boundaryAffine top c.re d (Complex.I + (if top then -t else t : ℝ)) =
      c + (d*t : ℝ) := by
  cases top <;> apply Complex.ext <;>
    simp [boundaryAffine,Complex.mul_re,Complex.mul_im,cylindricalSphereClearance] at hd ⊢ <;>
    linarith

/-- At clearance scale, each padded annulus of outer radius strictly
less than the true normal clearance stays in the physical open strip,
even though the sphere centres converge to its boundary. -/
theorem cylindrical_mixed_annulus_openStrip
    (top : Bool) {c : ℂ} {d α β : ℝ} (hd : d = cylindricalSphereClearance top c)
    (hpos : 0 < d) (hsmall : d < 1/2) (hβ : β < 1/2) :
    interiorNeckAnnulus c α (2*(d*β)) ⊆ SO := by
  intro z hz
  have hlt : 2*(d*β) < d := by nlinarith [mul_lt_mul_of_pos_left hβ hpos]
  have hz' : ‖z-c‖ < d := hz.2.trans_lt hlt
  have hi := (Complex.abs_im_le_norm (z-c)).trans_lt hz'
  rw [Complex.sub_im] at hi
  have hp := abs_lt.1 hi
  change z.im ∈ Ioo (0 : ℝ) 1
  cases top <;> simp [cylindricalSphereClearance] at hd <;> constructor <;> linarith

/-- Eventual localization in the original local coefficient window:
no one asserts the boundary base point itself lies in the open strip. -/
theorem cylindrical_mixed_annulus_eventually_local
    (top : Bool) (q : R2) {c : ℕ → ℂ} {d α : ℕ → ℝ} {β : ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hd : Tendsto d atTop (𝓝 0))
    (hpos : ∀ n, 0 < d n) (hD : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    (hβ : β < 1/2) :
    ∀ᶠ n in atTop, interiorNeckAnnulus (c n) (α n) (2*(d n*β)) ⊆ SO ∩ L ⁻¹' ball q 1 := by
  have hO : L ⁻¹' ball q 1 ∈ 𝓝 (LInv q) := by
    apply (isOpen_ball.preimage Complex.equivRealProdCLM.continuous).mem_nhds
    change L (LInv q) ∈ ball q 1
    rw [Complex.equivRealProdCLM.apply_symm_apply]
    exact mem_ball_self one_pos
  filter_upwards [hD,hd.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    eventually_cylindrical_annulus_subset hO hc hd] with n hn hn₀ hnn z hz
  exact ⟨cylindrical_mixed_annulus_openStrip top hn (hpos n) hn₀ hβ hz,hnn hz⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindricalSphereEdgeCentre_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindricalSphereEdgeCentre_tendsto

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_edge_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_edge_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_sphere_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_sphere_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_annulus_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_annulus_openStrip

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_annulus_eventually_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_annulus_eventually_local

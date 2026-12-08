module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentInterior
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingWitnessCore
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNativeReadoutGeometry
public import JainFirst.HigherConvergenceBasic
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingAffine
import all JainFirst.StripCompactnessRescaling

/-! The physical values sampled in a neck are read from the actual selected
affine parent and child graph convergence, including the terminal mark. -/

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

/-- Graph order-zero convergence along any moving sample inside the
actual original chart gives convergence of the corresponding physical
values. This requires neither a new subsequence nor a uniform limit
as the neck parameter approaches the puncture. -/
theorem cylindrical_selected_physical_affine_values
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    {aff : ℕ → ℂ → ℂ} {Γ : ℂ → R2 × Target} {S : Set ℂ} {v : ℕ → ℂ} {w : ℂ}
    (hw : w ∈ S) (hv : Tendsto v atTop (𝓝[S] w)) (hΓ : ContinuousWithinAt Γ S w)
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ aff n)
      (eG ∘ Γ) atTop S) :
    Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n (L (aff n (v n))))
      atTop (𝓝 (g (Γ w)).2) := by
  have he := (retained_cylindrical_bubble_graph_embedding (edge := edge))
  have h := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hw hVal
    (he.isImmersion.contMDiff.continuous.continuousAt.comp_continuousWithinAt hΓ)
  have h' := he.isEmbedding.isInducing.tendsto_nhds_iff.2 (h.comp (tendsto_id.prodMk hv))
  have h'' := ((continuous_snd.comp g.contMDiff.continuous).tendsto (Γ w)).comp h'
  change Tendsto (fun n ↦ (g (selectedWindowGaugedComplexGraph g u σ shift n (aff n (v n)))).2)
    atTop (𝓝 (g (Γ w)).2) at h''
  convert h'' using 1
  funext n
  rw [selectedBubbleWindowMap_eq,show (g (selectedWindowGaugedComplexGraph g u σ shift n
    (aff n (v n)))).2 = _ from congrArg Prod.snd
      (selectedWindowGaugedComplexGraph_recover g u σ shift n (aff n (v n)))]

/-- The outer ray is really based at the drifting child centre as seen
in the actual larger affine parent chart. The chart set can include its
boundary; eventual membership is in that same set. -/
theorem cylindrical_parent_interior_neck_ray
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    {d z : ℕ → ℂ} {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n ≠ 0)
    {Γ : ℂ → R2 × Target} {S : Set ℂ} {z₀ : ℂ} {t : ℝ}
    (ht : z₀+(t : ℂ) ∈ S)
    (hCentre : Tendsto (fun n ↦ (z n-d n)/(ρ n : ℂ) + (t : ℂ)) atTop (𝓝[S] (z₀+(t : ℂ))))
    (hΓ : ContinuousWithinAt Γ S (z₀+(t : ℂ)))
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ planeRescale (d n) (ρ n))
      (eG ∘ Γ) atTop S) :
    Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n (L (z n + (ρ n*t : ℝ))))
      atTop (𝓝 (g (Γ (z₀+(t : ℂ)))).2) := by
  simpa only [planeRescale_at_drifting_center _ _ (hρ _) _] using
    cylindrical_selected_physical_affine_values u σ shift g ht hCentre hΓ hVal

/-- The true inner plane scale reads the same original selected strip
and the physical value of the exact child terminal graph. -/
theorem cylindrical_child_interior_neck_ray
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    {z : ℕ → ℂ} {ε : ℕ → ℝ}
    {Γ : ℂ → R2 × Target} {S : Set ℂ} {t : ℝ}
    (ht : (t : ℂ) ∈ S) (hΓ : ContinuousWithinAt Γ S (t : ℂ))
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ planeRescale (z n) (ε n))
      (eG ∘ Γ) atTop S) :
    Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n (L (z n + (ε n*t : ℝ))))
      atTop (𝓝 (g (Γ (t : ℂ))).2) := by
  simpa only [planeRescale,Complex.real_smul,ofReal_mul] using
    cylindrical_selected_physical_affine_values u σ shift g ht (tendsto_const_nhdsWithin ht) hΓ hVal

/-- In the lower chart the genuine affine dilation has positive sign,
and in the upper chart it has negative sign in both source directions.
The anchor is the real projection of the actual child centre. -/
theorem cylindrical_boundary_affine_ray (top : Bool) (q : R2)
    (hq : q.2 = if top then 1 else 0) (z : ℂ) (hz : z.im = 0) (r t : ℝ) :
    LInv (boundarySourceAffine top q (z + (r*t : ℝ))) =
      boundaryAffine top (LInv (boundarySourceAffine top q z)).re r (t : ℂ) := by
  cases top <;> apply Complex.ext <;>
    simp [boundarySourceAffine,boundarySourceLinear_apply,boundaryAffine,Complex.mul_re,
      Complex.mul_im,hq,hz] <;> ring

theorem cylindrical_child_boundary_neck_ray
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {z : ℕ → ℂ} (hz : ∀ n, (z n).im = 0) {ε : ℕ → ℝ}
    {Γ : ℂ → R2 × Target} {t : ℝ}
    (hΓ : ContinuousWithinAt Γ boundaryHalfPlane (t : ℂ))
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘
        boundaryAffine top (LInv (boundarySourceAffine top q (z n))).re (ε n))
      (eG ∘ Γ) atTop boundaryHalfPlane) :
    Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
      (boundarySourceAffine top q (z n + (ε n*t : ℝ)))) atTop (𝓝 (g (Γ (t : ℂ))).2) := by
  have ht : (t : ℂ) ∈ boundaryHalfPlane := by change 0 ≤ (t : ℂ).im; simp
  have h := cylindrical_selected_physical_affine_values u σ shift g ht
    (tendsto_const_nhdsWithin ht) hΓ hVal
  have ht' (n : ℕ) : L (boundaryAffine top (LInv (boundarySourceAffine top q (z n))).re
      (ε n) (t : ℂ)) = boundarySourceAffine top q (z n + (ε n*t : ℝ)) := by
    rw [← cylindrical_boundary_affine_ray top q hq (z n) (hz n) (ε n) t,
      Complex.equivRealProdCLM.apply_symm_apply]
  simpa only [ht'] using h

private theorem realRay_tendsto_cocompact_complex :
    Tendsto (fun r : ℝ ↦ (r : ℂ)) atTop (cocompact ℂ) :=
  Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.comp atTop_le_cocompact

/-- The inner neck limit is the actual filled sphere mark, rather than
an arbitrary point in the compact target. -/
theorem cylindrical_sphere_neck_infinity
    {g : Gauge} {Γ : ℂ → R2 × Target} {y : Target}
    (hMark : Tendsto (fun z ↦ (g (Γ z)).2) (cocompact ℂ) (𝓝 y)) :
    Tendsto (fun r : ℝ ↦ (g (Γ (r : ℂ))).2) atTop (𝓝 y) :=
  hMark.comp realRay_tendsto_cocompact_complex

/-- The inner boundary ray reaches the genuine Cayley mark of the very
same selected terminal disc, including for the upper edge. -/
theorem cylindrical_disc_neck_infinity
    {D' : ContinuationData Ω} {g : Gauge} {p : R2} {K' label : Set Target}
    {A : ℝ} {Γ : ℂ → R2 × Target}
    (hDisc : SelectedPhysicalDiscAt D' g p label K' A Γ) :
    ∃ d : HolomorphicDisc Iret label (D'.complexStructure.freezeSmooth p),
      (∀ z ∈ boundaryHalfPlane, d.val ((z - Complex.I) / (z + Complex.I)) = (g (Γ z)).2) ∧
      d.val 1 ∈ label ∧ d.val 1 ∈ K' ∧
      Tendsto (fun r : ℝ ↦ (g (Γ (r : ℂ))).2) atTop (𝓝 (d.val 1)) := by
  obtain ⟨d,_,_,_,hRead,_,hLabel,hMark,hK⟩ := hDisc
  have ht : Tendsto (fun r : ℝ ↦ (r : ℂ)) atTop (Bornology.cobounded ℂ) := by
    rw [cobounded_eq_cocompact]
    exact realRay_tendsto_cocompact_complex
  have hhp : Tendsto (fun r : ℝ ↦ (r : ℂ)) atTop (𝓟 boundaryHalfPlane) :=
    tendsto_principal.2 (Eventually.of_forall fun r ↦ by change 0 ≤ (r : ℂ).im; simp)
  exact ⟨d,hRead,hLabel,hK (mem_closedBall.2 (by simp)),hMark.comp (tendsto_inf.2 ⟨ht,hhp⟩)⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_physical_affine_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_physical_affine_values

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_parent_interior_neck_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_parent_interior_neck_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_child_interior_neck_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_child_interior_neck_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_boundary_affine_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_boundary_affine_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_child_boundary_neck_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_child_boundary_neck_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_sphere_neck_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_sphere_neck_infinity

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_disc_neck_infinity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_disc_neck_infinity

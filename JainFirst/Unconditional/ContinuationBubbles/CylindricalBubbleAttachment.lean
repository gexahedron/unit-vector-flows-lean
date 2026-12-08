module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentBoundary
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentRays

/-! The paired actual affine limits attach at the same physical point when
the original padded neck has small residual energy. -/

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

/-- Matching a physical sphere to the actual parent in a selected
cylindrical window, with its literal original-space affine graph readout.
The small padded mass is a separate premise: it is not a consequence of
the mere existence of the two chosen rescalings. -/
theorem cylindrical_actual_sphere_neck_attachment
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    {K' : Set Target} {q : R2} {x y : Target}
    (hNeck : CylindricalSelectedInteriorNeck u σ shift K' q x)
    {d z : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 (LInv q))) (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0))
    {Γp Γc : ℂ → R2 × Target} {S : Set ℂ} {z₀ : ℂ}
    (hPVal : TendstoLocallyUniformlyOn
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ planeRescale (d n) (ρ n))
      (eG ∘ Γp) atTop S)
    (hCVal : TendstoLocallyUniformly
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ planeRescale (z n) (ε n))
      (eG ∘ Γc) atTop)
    (hPCont : ContinuousOn Γp S) (hCCont : Continuous Γc)
    (hParentK : ∀ t : ℝ, (g (Γp (z₀ + (t : ℂ)))).2 ∈ K')
    (hChildK : ∀ w : ℂ, (g (Γc w)).2 ∈ K') (hy : y ∈ K')
    (hParent : Tendsto (fun t : ℝ ↦ (g (Γp (z₀ + (t : ℂ)))).2) (𝓝[>] 0) (𝓝 x))
    (hMark : Tendsto (fun w ↦ (g (Γc w)).2) (cocompact ℂ) (𝓝 y)) :
    ∃ η > 0, ∃ θ > 0, ∀ {α β : ℝ}, 0 < α → 0 < β →
      (∀ t ∈ Ioo 0 (2*β/3), z₀+(t : ℂ) ∈ S ∧
        Tendsto (fun n ↦ (z n-d n)/(ρ n : ℂ) + (t : ℂ)) atTop (𝓝[S] (z₀+(t : ℂ)))) →
      (∀ᶠ n in atTop, cylindricalSelectedInteriorPaddedMass u σ shift n
        (z n) (ε n) (ρ n) α β < θ) →
      (∀ᶠ n in atTop, let qn := L (z n + (ρ n*β : ℝ));
        dist (en (qn,selectedBubbleWindowMap u σ shift n qn)) (en (q,x)) < η) →
      x = y := by
  obtain ⟨η,hη,θ,hθ,h⟩ := hNeck
  refine ⟨η,hη,θ,hθ,?_⟩
  intro α β hα hβ hOuter hm hA
  refine h hz hε hρ hε₀ hρ₀ hRatio hα hβ hm hA
    (fun t _ ↦ hParentK t) (fun t _ ↦ hChildK (t : ℂ)) hy
    hParent (cylindrical_sphere_neck_infinity hMark) ?_ ?_
  · intro t ht
    obtain ⟨hs,ht₀⟩ := hOuter t ht
    exact cylindrical_parent_interior_neck_ray u σ shift g (fun n ↦ (hρ n).ne')
      hs ht₀ (hPCont _ hs) hPVal
  · intro t _
    exact cylindrical_child_interior_neck_ray u σ shift g (mem_univ (t : ℂ))
      hCCont.continuousWithinAt (tendstoLocallyUniformlyOn_univ.2 hCVal)

/-- Matching an actual selected child disc to a physical outer parent
value. Both rays use the same original strip sequence and the exact
signed affine chart; this is physical point equality, not merely common
membership in the frozen boundary label. -/
theorem cylindrical_actual_disc_neck_attachment
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    (top : Bool) {K' : Set Target} {q : R2} (hq : q.2 = if top then 1 else 0) {x : Target}
    (hNeck : CylindricalSelectedBoundaryNeck u σ shift g K' top q x)
    {z : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 0)) (hzReal : ∀ n, (z n).im = 0) (hε : ∀ n, 0 < ε n)
    (hρ : ∀ n, 0 < ρ n) (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0))
    {Γp Γc : ℂ → R2 × Target} {S : Set ℂ} {chartPoint : ℝ → ℂ}
    {aff : ℕ → ℂ → ℂ} {D' : ContinuationData Ω} {label : Set Target} {A : ℝ}
    (hPVal : TendstoLocallyUniformlyOn
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ aff n) (eG ∘ Γp) atTop S)
    (hCVal : TendstoLocallyUniformlyOn
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘
        boundaryAffine top (LInv (boundarySourceAffine top q (z n))).re (ε n))
      (eG ∘ Γc) atTop boundaryHalfPlane)
    (hPCont : ContinuousOn Γp S) (hCCont : ContinuousOn Γc boundaryHalfPlane)
    (hDisc : SelectedPhysicalDiscAt D' g q label K' A Γc)
    (hParentK : ∀ t : ℝ, (g (Γp (chartPoint t))).2 ∈ K')
    (hParent : Tendsto (fun t : ℝ ↦ (g (Γp (chartPoint t))).2) (𝓝[>] 0) (𝓝 x)) :
    ∃ d : HolomorphicDisc Iret label (D'.complexStructure.freezeSmooth q),
      (∀ w ∈ boundaryHalfPlane, d.val ((w - Complex.I) / (w + Complex.I)) = (g (Γc w)).2) ∧
      ∃ η > 0, ∃ θ > 0, ∀ {α β : ℝ}, 0 < α → 0 < β →
        (∀ t ∈ Ioo 0 (2*β/3), chartPoint t ∈ S ∧
          ∃ a : ℕ → ℂ, Tendsto a atTop (𝓝[S] (chartPoint t)) ∧
            ∀ᶠ n in atTop, L (aff n (a n)) = boundarySourceAffine top q (z n + (ρ n*t : ℝ))) →
        (∀ᶠ n in atTop, cylindricalSelectedBoundaryPaddedMass u σ shift top q n
          (z n) (ε n) (ρ n) α β < θ) →
        (∀ᶠ n in atTop, let qn := boundarySourceAffine top q (z n + (ρ n*β : ℝ));
          dist (en (g.symm (qn,selectedBubbleWindowMap u σ shift n qn))) (en (g.symm (q,x))) < η) →
        x = d.val 1 := by
  obtain ⟨d,_,_,_,hRead,_,_,hMark,hDK⟩ := hDisc
  obtain ⟨η,hη,θ,hθ,h⟩ := hNeck
  have hReal (t : ℝ) : (t : ℂ) ∈ boundaryHalfPlane := by change 0 ≤ (t : ℂ).im; simp
  have hCK (t : ℝ) : (g (Γc (t : ℂ))).2 ∈ K' := by
    have heq : d.val (((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I)) = (g (Γc (t : ℂ))).2 :=
      hRead _ (hReal t)
    rw [← heq]
    apply hDK
    rw [mem_closedBall,dist_zero_right,norm_div,TauCeti.norm_sub_I_div_norm_add_I_ofReal]
  have hMark' : Tendsto (fun r : ℝ ↦ (g (Γc (r : ℂ))).2) atTop (𝓝 (d.val 1)) := by
    have hCo : Tendsto (fun r : ℝ ↦ (r : ℂ)) atTop (Bornology.cobounded ℂ) := by
      rw [cobounded_eq_cocompact]
      exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.comp atTop_le_cocompact
    have hHp : Tendsto (fun r : ℝ ↦ (r : ℂ)) atTop (𝓟 boundaryHalfPlane) :=
      tendsto_principal.2 (Eventually.of_forall hReal)
    exact hMark.comp (tendsto_inf.2 ⟨hCo,hHp⟩)
  refine ⟨d,hRead,η,hη,θ,hθ,?_⟩
  intro α β hα hβ hOuter hm hA
  refine h hz hε hρ hε₀ hρ₀ hRatio hzReal hα hβ hm hA (fun t _ ↦ hParentK t)
    (fun t _ ↦ hCK t) (hDK (mem_closedBall.2 (by simp))) hParent hMark' ?_ ?_
  · intro t ht
    obtain ⟨hs,a,ha,heq⟩ := hOuter t ht
    refine (cylindrical_selected_physical_affine_values u σ shift g hs ha (hPCont _ hs) hPVal).congr' ?_
    exact heq.mono fun n hn ↦ congrArg (selectedBubbleWindowMap u σ shift n) hn
  · intro t _
    exact cylindrical_child_boundary_neck_ray u σ shift g top hq hzReal (hCCont _ (hReal t)) hCVal

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_sphere_neck_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_sphere_neck_attachment

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_neck_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_disc_neck_attachment

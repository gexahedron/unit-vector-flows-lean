module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleMixedAttachmentInterior

/-! A boundary parent and a whole-plane sphere share an actual comparable
clearance chart, with true signed readback on both necks. -/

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

/-- Real edge rays of the comparable chart use the true projected
sphere centre, not a centre chosen by outer rescaling. -/
theorem cylindrical_mixed_comparable_edge_values
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {c : ℕ → ℂ} {d : ℕ → ℝ} {Γ : ℂ → R2 × Target} {S : Set ℂ} {t : ℝ}
    (ht : (t : ℂ) ∈ S) (hΓ : ContinuousWithinAt Γ S (t : ℂ))
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ boundaryAffine top (c n).re (d n))
      (eG ∘ Γ) atTop S) :
    Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
      (boundarySourceAffine top q (cylindricalSphereEdgeCentre top q (c n) + (d n*t : ℝ))))
      atTop (𝓝 (g (Γ (t : ℂ))).2) := by
  have h := cylindrical_selected_physical_affine_values u σ shift g ht
    (tendsto_const_nhdsWithin ht) hΓ hVal
  simpa only [cylindrical_mixed_edge_ray top q hq] using h

/-- The comparable scale also reads the moving interior sphere-centred
ray; at the upper edge only the horizontal direction changes. The
positive comparable scale need agree with actual clearance only
eventually, allowing arbitrary finite initial terms. -/
theorem cylindrical_mixed_comparable_sphere_values
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    (top : Bool)
    {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    {Γ : ℂ → R2 × Target} {S : Set ℂ} {t : ℝ}
    (ht : Complex.I + (if top then -t else t : ℝ) ∈ S)
    (hΓ : ContinuousWithinAt Γ S (Complex.I + (if top then -t else t : ℝ)))
    (hVal : TendstoLocallyUniformlyOn
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ boundaryAffine top (c n).re (d n))
      (eG ∘ Γ) atTop S) :
    Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n (L (c n + (d n*t : ℝ))))
      atTop (𝓝 (g (Γ (Complex.I + (if top then -t else t : ℝ)))).2) := by
  refine (cylindrical_selected_physical_affine_values u σ shift g ht
    (tendsto_const_nhdsWithin ht) hΓ hVal).congr' ?_
  filter_upwards [hClear] with n hn
  rw [cylindrical_mixed_sphere_ray top (c n) (d n) t hn]

/-- Physical boundary-to-sphere attachment at an original moving or
signed autonomous edge. The same actual comparable half-plane chart
supplies the constant intermediary along both rays; its value is
required to be a single original physical point. The two padded energy
budgets remain explicit. This does not claim that comparability alone
extracts a constant intermediary or rules out further bubbles. -/
theorem cylindrical_actual_mixed_sphere_neck_attachment
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K' : Set Target} {x middle y : Target}
    (hOuterNeck : CylindricalSelectedBoundaryNeck u σ shift g K' top q x)
    (hInnerNeck : CylindricalSelectedClearanceSphereNeck u σ shift top K' q middle)
    {c : ℕ → ℂ} {ε d ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hε : ∀ n, 0 < ε n)
    (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hInnerRatio : Tendsto (fun n ↦ ε n / d n) atTop (𝓝 0))
    (hOuterRatio : Tendsto (fun n ↦ d n / ρ n) atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    {Γm Γc : ℂ → R2 × Target} {S : Set ℂ}
    (hMVal : TendstoLocallyUniformlyOn
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ boundaryAffine top (c n).re (d n))
      (eG ∘ Γm) atTop S)
    (hMCont : ContinuousOn Γm S) (hConstant : ∀ z ∈ S, (g (Γm z)).2 = middle)
    (hCVal : TendstoLocallyUniformly
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ planeRescale (c n) (ε n))
      (eG ∘ Γc) atTop)
    (hCCont : Continuous Γc) (hChildK : ∀ w : ℂ, (g (Γc w)).2 ∈ K')
    (hMiddle : middle ∈ K') (hy : y ∈ K')
    (hChildMark : Tendsto (fun w ↦ (g (Γc w)).2) (cocompact ℂ) (𝓝 y))
    {parent : ℝ → Target}
    (hParentK : MapsTo parent univ K') (hParent : Tendsto parent (𝓝[>] 0) (𝓝 x)) :
    ∃ η > 0, ∃ θ₀ > 0, ∃ θ₁ > 0, ∀ {α₀ β₀ α₁ β₁ : ℝ},
      0 < α₀ → 0 < β₀ → 0 < α₁ → β₁ ∈ Ioo 0 (1/2) →
      (∀ R ≥ 2*α₀, (R : ℂ) ∈ S) →
      (∀ t ∈ Ioc 0 β₁, Complex.I + (if top then -t else t : ℝ) ∈ S) →
      (∀ t ∈ Ioo 0 (2*β₀/3), Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top q (cylindricalSphereEdgeCentre top q (c n) + (ρ n*t : ℝ))))
          atTop (𝓝 (parent t))) →
      (∀ᶠ n in atTop, cylindricalSelectedBoundaryPaddedMass u σ shift top q n
        (cylindricalSphereEdgeCentre top q (c n)) (d n) (ρ n) α₀ β₀ < θ₀) →
      (∀ᶠ n in atTop, cylindricalSelectedInteriorPaddedMass u σ shift n
        (c n) (ε n) (d n) α₁ β₁ < θ₁) →
      (∀ᶠ n in atTop, let qn := boundarySourceAffine top q (cylindricalSphereEdgeCentre top q (c n) + (ρ n*β₀ : ℝ));
        dist (en (g.symm (qn,selectedBubbleWindowMap u σ shift n qn))) (en (g.symm (q,x))) < η) →
      x = y := by
  obtain ⟨η,hη,θ₀,hθ₀,hOut⟩ := hOuterNeck
  obtain ⟨θ₁,hθ₁,hIn⟩ := hInnerNeck
  refine ⟨η,hη,θ₀,hθ₀,θ₁,hθ₁,?_⟩
  intro α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁ hMEdge hMSphere hParentR hMass₀ hMass₁ hAnchor
  have hxm : x = middle := by
    refine hOut (cylindricalSphereEdgeCentre_tendsto top q hc) hd hρ hd₀ hρ₀ hOuterRatio
      (fun n ↦ cylindricalSphereEdgeCentre_im top q (c n)) hα₀ hβ₀ hMass₀ hAnchor
      hParentK (fun _ _ ↦ hMiddle) hMiddle hParent tendsto_const_nhds hParentR ?_
    intro R hR
    have ht := hMEdge R hR
    have h := cylindrical_mixed_comparable_edge_values u σ shift g top hq ht (hMCont _ ht) hMVal
    simpa only [hConstant _ ht] using h
  have hmy : middle = y := by
    refine hIn hc hε hd hε₀ hd₀ hInnerRatio hClear hα₁ hβ₁ hMass₁ ?_
      (fun t _ ↦ hChildK (t : ℂ)) hy (cylindrical_sphere_neck_infinity hChildMark) ?_
    · intro t ht
      have hw := hMSphere t ht
      have h := cylindrical_mixed_comparable_sphere_values u σ shift g top hClear
        hw (hMCont _ hw) hMVal
      simpa only [hConstant _ hw] using h
    · intro t _
      exact cylindrical_child_interior_neck_ray u σ shift g (mem_univ (t : ℂ))
        hCCont.continuousWithinAt (tendstoLocallyUniformlyOn_univ.2 hCVal)
  exact hxm.trans hmy

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_comparable_edge_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_comparable_edge_values

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_comparable_sphere_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_comparable_sphere_values

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_sphere_neck_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_mixed_sphere_neck_attachment

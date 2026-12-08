module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryCore

/-! Only the constant comparable branch invokes the direct mixed neck.
A nonconstant chart is returned with its two separate physical marks. -/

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

/-- The actual comparable outcome dispatches to either physical equality
of the old two marks (with the explicit two padded mass conditions) or
the correct new comparable disc candidate. This statement cannot
discard a nonconstant intermediary by gluing directly across it. -/
theorem cylindrical_mixed_attach_or_keep_comparable_disc
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    {D' : ContinuationData Ω} (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K' lo' hi' : Set Target} {x y : Target}
    (hOuter : CylindricalSelectedBoundaryNeck u σ shift g K' top q x)
    (hInner : ∀ middle ∈ K', CylindricalSelectedClearanceSphereNeck u σ shift top K' q middle)
    {c : ℕ → ℂ} {ε d ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hε : ∀ n, 0 < ε n)
    (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hInnerRatio : Tendsto (fun n ↦ ε n / d n) atTop (𝓝 0))
    (hOuterRatio : Tendsto (fun n ↦ d n / ρ n) atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    {Γm Γc : ℂ → R2 × Target} {Z : Finset ℂ}
    (hGraph : CylindricalComparableGraph u σ shift D' g top c d Z Γm)
    (hCVal : TendstoLocallyUniformly
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ aff (c n) (ε n))
      (eG ∘ Γc) atTop)
    (hCCont : Continuous Γc) (hChildK : ∀ w : ℂ, (g (Γc w)).2 ∈ K') (hy : y ∈ K')
    (hChildMark : Tendsto (fun w ↦ (g (Γc w)).2) (cocompact ℂ) (𝓝 y))
    {parent : ℝ → Target}
    (hParentK : MapsTo parent univ K') (hParent : Tendsto parent (𝓝[>] 0) (𝓝 x))
    {B : ℝ}
    (hResult : (∃ middle ∈ K', ∀ z ∈ HP \ (Z : Set ℂ), (g (Γm z)).2 = middle) ∨
      Nonempty (CylindricalComparableDiscCandidate u σ shift D' top q lo' hi' K'
        c d Z (fun z ↦ (g (Γm z)).2) B))
    (hPadded : ∀ η > 0, ∀ θ₀ > 0, ∀ θ₁ > 0,
      ∃ α₀ β₀ α₁ β₁ : ℝ, 0 < α₀ ∧ 0 < β₀ ∧ 0 < α₁ ∧ β₁ ∈ Ioo 0 (1/2) ∧
        (∀ R ≥ 2*α₀, (R : ℂ) ∈ HP \ (Z : Set ℂ)) ∧
        (∀ t ∈ Ioc 0 β₁, Complex.I + (if top then -t else t : ℝ) ∈ HP \ (Z : Set ℂ)) ∧
        (∀ t ∈ Ioo 0 (2*β₀/3), Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
          (boundarySourceAffine top q (cylindricalSphereEdgeCentre top q (c n) + (ρ n*t : ℝ))))
            atTop (𝓝 (parent t))) ∧
        (∀ᶠ n in atTop, cylindricalSelectedBoundaryPaddedMass u σ shift top q n
          (cylindricalSphereEdgeCentre top q (c n)) (d n) (ρ n) α₀ β₀ < θ₀) ∧
        (∀ᶠ n in atTop, cylindricalSelectedInteriorPaddedMass u σ shift n
          (c n) (ε n) (d n) α₁ β₁ < θ₁) ∧
        (∀ᶠ n in atTop, let qn := boundarySourceAffine top q (cylindricalSphereEdgeCentre top q (c n) + (ρ n*β₀ : ℝ));
          dist (en (g.symm (qn,selectedBubbleWindowMap u σ shift n qn))) (en (g.symm (q,x))) < η)) :
    x = y ∨ Nonempty (CylindricalComparableDiscCandidate u σ shift D' top q lo' hi' K'
      c d Z (fun z ↦ (g (Γm z)).2) B) := by
  rcases hResult with ⟨middle,hm,hConst⟩ | hDisc
  · apply Or.inl
    obtain ⟨η,hη,θ₀,hθ₀,θ₁,hθ₁,h⟩ :=
      cylindrical_actual_mixed_sphere_neck_attachment u σ shift g top hq hOuter (hInner middle hm)
        hc hε hd hρ hε₀ hd₀ hρ₀ hInnerRatio hOuterRatio hClear hGraph.values
        hGraph.smooth.continuousOn hConst hCVal hCCont hChildK hm hy hChildMark hParentK hParent
    obtain ⟨α₀,β₀,α₁,β₁,ha,hb,hc',hd',hEdge,hSphere,hOut,hM₀,hM₁,hAnchor⟩ :=
      hPadded η hη θ₀ hθ₀ θ₁ hθ₁
    exact h ha hb hc' hd' hEdge hSphere hOut hM₀ hM₁ hAnchor
  · exact Or.inr hDisc

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_attach_or_keep_comparable_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_attach_or_keep_comparable_disc

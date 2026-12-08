module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedForestClearance
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediarySite
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentRays

/-! The inserted comparable disc has two true matched marks, using both
original padded necks and the same actual filled physical limit. -/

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

/-- A terminal payload's complete image confinement transfers to its
exact chart, including actual filled exceptional values. -/
theorem cylindrical_payload_chart_confined
    {D' : ContinuationData Ω} {q : R2} {lo' hi' K' : Set Target}
    {S : Set ℂ} {v : ℂ → Target} (T : FrozenPayloadOnChart D' q lo' hi' K' v S) :
    MapsTo v S K' := by
  have h (P : NativeFrozenBubblePayload D' q lo' hi') (hc : P.Confined K') :
      MapsTo P.affineMap P.affineDomain K' := by
    cases P with
    | sphere s hn hp =>
      exact fun z _ ↦ hc (z : OnePoint ℂ)
    | disc top hq d hn hp =>
      intro z hz
      exact hc ((TauCeti.bijOn_sub_I_div_add_I_im_nonneg.mapsTo (show 0 ≤ z.im from hz)).1)
  intro z hz
  rw [←T.readback hz]
  exact h T.payload T.confined (T.domain ▸ hz)

/-- Its infinity mark really lies on the original frozen lower or
upper label. The marked value over the interior point i need not. -/
theorem CylindricalComparableDiscCandidate.infinity_mem_actual_label
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {σ : ℕ → ℕ} {shift : ℕ → ℝ}
    {D' : ContinuationData Ω} {top : Bool} {q : R2} {lo' hi' K' : Set Target}
    {c : ℕ → ℂ} {d : ℕ → ℝ} {Z : Finset ℂ} {v : ℂ → Target} {B : ℝ}
    (C : CylindricalComparableDiscCandidate u σ shift D' top q lo' hi' K' c d Z v B) :
    C.chart.terminal.payload.attachmentValue ∈ if top then hi' else lo' := by
  rw [C.infinity_mark]
  exact C.original_disc.val.boundary (by simp [discBoundary])

/-- The genuine original edge parent attaches to the comparable disc's
infinity mark, while the old actual whole-plane sphere attaches to
the comparable disc's filled value at i. These are separate equalities
with separately measured padded physical mass hypotheses. -/
theorem cylindrical_inserted_disc_mixed_marks
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ) (g : Gauge)
    {D' : ContinuationData Ω} (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {lo' hi' K' : Set Target} (hKc : IsCompact K') {x y : Target}
    (hOuter : CylindricalSelectedBoundaryNeck u σ shift g K' top q x)
    {c : ℕ → ℂ} {ε d ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hε : ∀ n, 0 < ε n)
    (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hInnerRatio : Tendsto (fun n ↦ ε n / d n) atTop (𝓝 0))
    (hOuterRatio : Tendsto (fun n ↦ d n / ρ n) atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    {Γm Γc : ℂ → R2 × Target} {Z : Finset ℂ} {B : ℝ}
    (hGraph : CylindricalComparableGraph u σ shift D' g top c d Z Γm)
    (C : CylindricalComparableDiscCandidate u σ shift D' top q lo' hi' K'
      c d Z (fun z ↦ (g (Γm z)).2) B)
    (hInner : CylindricalSelectedClearanceMarkedNeck u σ shift top K' q (C.chart.map Complex.I))
    (hCVal : TendstoLocallyUniformly
      (fun n ↦ eG ∘ selectedWindowGaugedComplexGraph g u σ shift n ∘ aff (c n) (ε n))
      (eG ∘ Γc) atTop)
    (hCCont : Continuous Γc) (hChildK : ∀ w : ℂ, (g (Γc w)).2 ∈ K') (hy : y ∈ K')
    (hChildMark : Tendsto (fun w ↦ (g (Γc w)).2) (cocompact ℂ) (𝓝 y))
    {parent : ℝ → Target}
    (hParentK : MapsTo parent univ K') (hParent : Tendsto parent (𝓝[>] 0) (𝓝 x)) :
    ∃ η₀ > 0, ∃ θ₀ > 0, ∃ η₁ > 0, ∃ θ₁ > 0, ∀ {α₀ β₀ α₁ β₁ : ℝ},
      0 < α₀ → 0 < β₀ → 0 < α₁ → β₁ ∈ Ioo 0 (1/2) →
      (∀ R ≥ 2*α₀, (R : ℂ) ∈ HP \ (Z : Set ℂ)) →
      (∀ t ∈ Ioo 0 (2*β₁/3), Complex.I + (if top then -t else t : ℝ) ∈ HP \ (Z : Set ℂ)) →
      (∀ t ∈ Ioo 0 (2*β₀/3), Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (boundarySourceAffine top q (cylindricalSphereEdgeCentre top q (c n) + (ρ n*t : ℝ))))
          atTop (𝓝 (parent t))) →
      (∀ᶠ n in atTop, cylindricalSelectedBoundaryPaddedMass u σ shift top q n
        (cylindricalSphereEdgeCentre top q (c n)) (d n) (ρ n) α₀ β₀ < θ₀) →
      (∀ᶠ n in atTop, cylindricalSelectedInteriorPaddedMass u σ shift n
        (c n) (ε n) (d n) α₁ β₁ < θ₁) →
      (∀ᶠ n in atTop, let qn := boundarySourceAffine top q (cylindricalSphereEdgeCentre top q (c n) + (ρ n*β₀ : ℝ));
        dist (en (g.symm (qn,selectedBubbleWindowMap u σ shift n qn))) (en (g.symm (q,x))) < η₀) →
      (∀ᶠ n in atTop, let qn := L (c n + (d n*β₁ : ℝ));
        dist (en (qn,selectedBubbleWindowMap u σ shift n qn)) (en (q,C.chart.map Complex.I)) < η₁) →
      C.chart.terminal.payload.attachmentValue = x ∧ y = C.chart.map Complex.I := by
  obtain ⟨η₀,hη₀,θ₀,hθ₀,hOut⟩ := hOuter
  obtain ⟨η₁,hη₁,θ₁,hθ₁,hIn⟩ := hInner
  have hK : MapsTo C.chart.map HP K' := C.domain ▸ cylindrical_payload_chart_confined C.chart.terminal
  let ray (t : ℝ) := Complex.I + (if top then -t else t : ℝ)
  have hRay (t : ℝ) : ray t ∈ HP := by
    change 0 ≤ (ray t).im
    cases top <;> simp [ray]
  have hReal (t : ℝ) : (t : ℂ) ∈ HP := by change 0 ≤ (t : ℂ).im; simp
  have hI : Complex.I ∈ HP := by change 0 ≤ Complex.I.im; simp
  have hInf : Tendsto (fun t : ℝ ↦ C.chart.map (t : ℂ)) atTop
      (𝓝 (C.chart.terminal.payload.attachmentValue)) := by
    rw [C.infinity_mark]
    have hMark := boundary_bubble_tendsto_infinity_mark C.original_disc.val C.cayley_read
    have hCo : Tendsto (fun t : ℝ ↦ (t : ℂ)) atTop (Bornology.cobounded ℂ) := by
      rw [cobounded_eq_cocompact]
      exact realRay_tendsto_cocompact_complex
    have hp : Tendsto (fun t : ℝ ↦ (t : ℂ)) atTop (𝓟 HP) :=
      tendsto_principal.2 (Eventually.of_forall hReal)
    exact hMark.comp (tendsto_inf.2 ⟨hCo,hp⟩)
  have hInfK : C.chart.terminal.payload.attachmentValue ∈ K' :=
    hKc.isClosed.mem_of_tendsto hInf (Eventually.of_forall fun t ↦ hK (hReal t))
  have hPInner : Tendsto (fun t ↦ C.chart.map (ray t)) (𝓝[>] (0 : ℝ)) (𝓝 (C.chart.map Complex.I)) := by
    have h₀ : ray 0 = Complex.I := by cases top <;> simp [ray]
    have hc' : Continuous ray := by cases top <;> simp only [ray,ite_true,Bool.false_eq_true,ite_false]
                                    <;> fun_prop
    have hWithin : Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝[HP] Complex.I) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,Eventually.of_forall hRay⟩
      rw [← h₀]
      exact hc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (C.smooth_filled.continuousOn _ hI).tendsto.comp hWithin
  refine ⟨η₀,hη₀,θ₀,hθ₀,η₁,hη₁,θ₁,hθ₁,?_⟩
  intro α₀ β₀ α₁ β₁ hα₀ hβ₀ hα₁ hβ₁ hMEdge hMSphere hParentR hMass₀ hMass₁ hAnchor₀ hAnchor₁
  constructor
  · symm
    refine hOut (cylindricalSphereEdgeCentre_tendsto top q hc) hd hρ hd₀ hρ₀ hOuterRatio
      (fun n ↦ cylindricalSphereEdgeCentre_im top q (c n)) hα₀ hβ₀ hMass₀ hAnchor₀
      hParentK (fun t _ ↦ hK (hReal t)) hInfK hParent hInf hParentR ?_
    intro R hR
    have ht := hMEdge R hR
    rw [C.agrees_off ht]
    exact cylindrical_mixed_comparable_edge_values u σ shift g top hq ht
      (hGraph.smooth.continuousOn _ ht) hGraph.values
  · symm
    refine hIn hc hε hd hε₀ hd₀ hInnerRatio hClear hα₁ hβ₁ hMass₁ hAnchor₁
      (fun t _ ↦ hK (hRay t)) (fun t _ ↦ hChildK (t : ℂ)) hy hPInner
      (cylindrical_sphere_neck_infinity hChildMark) ?_ ?_
    · intro t ht
      have hw := hMSphere t ht
      change Tendsto _ _ (𝓝 (C.chart.map (ray t)))
      rw [C.agrees_off (show ray t ∈ HP \ (Z : Set ℂ) from hw)]
      exact cylindrical_mixed_comparable_sphere_values u σ shift g top hClear hw
        (hGraph.smooth.continuousOn _ hw) hGraph.values
    · intro t _
      exact cylindrical_child_interior_neck_ray u σ shift g (mem_univ (t : ℂ))
        hCCont.continuousWithinAt (tendstoLocallyUniformlyOn_univ.2 hCVal)

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_payload_chart_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_payload_chart_confined

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalComparableDiscCandidate.infinity_mem_actual_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalComparableDiscCandidate.infinity_mem_actual_label

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_inserted_disc_mixed_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_inserted_disc_mixed_marks

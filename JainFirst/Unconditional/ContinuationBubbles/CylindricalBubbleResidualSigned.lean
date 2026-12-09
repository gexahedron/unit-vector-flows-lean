module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualMixed
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualBoundary
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableNativeAffineReadback
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableFootprint
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualPhysical
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryFootprint

/-! A genuinely signed boundary comparable window can only yield a new
terminal at its exact original centre and signed scale. -/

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

/-- The strict selected signed probe's mass is exactly the original
continuation integral over the unrescaled real footprint. -/
theorem CylindricalBoundaryResidualProbe.original_mass
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {σ : ℕ → ℕ} {s : ℕ → ℝ}
    {top : Bool} {q : R2} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (P : CylindricalBoundaryResidualProbe u σ s top q c ε ρ) :
    ∀ᶠ n in atTop,
      let T := originalNeckProbeFootprint (boundarySourceAffine top q) (s (P.pick n))
        (boundaryNeckProbe (c (P.pick n)) (P.z n))
      T ⊆ Floer.closedStrip ∧
        P.threshold ≤ ∫ z in T,continuationDensity D (u (σ (P.pick n))).map z := by
  filter_upwards [P.support,P.native_charge] with n hS hMass
  exact ⟨originalNeckProbeFootprint_subset (s (P.pick n)) hS,
    hMass.trans_eq (integral_original_neck_probe u (σ ∘ P.pick) (s ∘ P.pick) n
      (measurePreserving_boundarySourceAffine top q) (measurableEmbedding_boundarySourceAffine top q) hS)⟩

/-- A selected signed probe gives positive original density on a
single compact comparable annulus. This is the untrimmed annulus: it
does not assert positive density after deleting old affine intrusions. -/
theorem CylindricalBoundaryResidualProbe.comparable_annulus_charge
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {σ : ℕ → ℕ} {s : ℕ → ℝ}
    {top : Bool} {q : R2} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (P : CylindricalBoundaryResidualProbe u σ s top q c ε ρ)
    (hc : ∀ n, (c n).im = 0) :
    ∀ᶠ n in atTop,
      let d := ‖P.z n-c (P.pick n)‖
      P.threshold ≤ ∫ x in boundaryNeckHalfAnnulus 0 (1/2) (3/2),
        d^2 * selectedShiftedBubbleDensity u (σ ∘ P.pick) (s ∘ P.pick) n
          (LInv (boundarySourceAffine top q (aff (c (P.pick n)) d x))) := by
  let B := boundarySourceAffine top q
  let f := Complex.measurableEquivRealProd.symm ∘ B
  have hMP : MeasurePreserving f := Complex.volume_preserving_equiv_real_prod.symm.comp
    (measurePreserving_boundarySourceAffine top q)
  have hME : MeasurableEmbedding f := Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
    (measurableEmbedding_boundarySourceAffine top q)
  filter_upwards [P.native_charge] with n hMass
  let g (x : ℂ) := selectedShiftedBubbleDensity u (σ ∘ P.pick) (s ∘ P.pick) n (LInv (B x))
  have hInt : Integrable g := (hMP.integrable_comp_emb hME).2
    (selected_shifted_bubble_density_control u (σ ∘ P.pick) (s ∘ P.pick) n).1
  have hNonneg (x : ℂ) : 0 ≤ g x :=
    (selected_shifted_bubble_density_control u (σ ∘ P.pick) (s ∘ P.pick) n).2.1 _
  exact hMass.trans (boundary_neck_probe_mass_le_fixed_window (hc (P.pick n)) (P.dpos n) rfl hInt hNonneg)

/-- Coordinate bookkeeping for the actual signed real-centred half-plane.
The auxiliary imaginary coordinate encodes the scale and is never
asserted to be a physical concentration point. -/
def cylindricalSignedComparableParameter (top : Bool) (q : R2) (c : ℂ) (d : ℝ) : ℂ :=
  ⟨q.1 + (if top then -c.re else c.re), q.2 + (if top then -d else d)⟩

theorem cylindrical_signed_comparable_parameter
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hcR : ∀ n, (c n).im = 0)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0)) :
    let v (n : ℕ) := cylindricalSignedComparableParameter top q (c n) (d n)
    Tendsto v atTop (𝓝 (LInv q)) ∧
    (∀ n, cylindricalSphereClearance top (v n) = d n) ∧
    (∀ n, L ∘ boundaryAffine top (v n).re (d n) =
      boundarySourceAffine top q ∘ aff (c n) (d n)) ∧
    (∀ (s : ℕ → ℝ) n, cylindricalComparableCentre top s v n =
      (s n : ℂ) + LInv (boundarySourceAffine top q (c n))) := by
  let v (n : ℕ) := cylindricalSignedComparableParameter top q (c n) (d n)
  have hRe : Tendsto (fun n ↦ (c n).re) atTop (𝓝 0) := Complex.continuous_re.tendsto 0 |>.comp hc
  have hV : Tendsto (L ∘ v) atTop (𝓝 q) := by
    have h₁ : Tendsto (fun n ↦ q.1 + (if top then -(c n).re else (c n).re)) atTop (𝓝 q.1) := by
      cases top
      · simpa using tendsto_const_nhds.add hRe
      · simpa using tendsto_const_nhds.add hRe.neg
    have h₂ : Tendsto (fun n ↦ q.2 + (if top then -d n else d n)) atTop (𝓝 q.2) := by
      cases top
      · simpa using tendsto_const_nhds.add hd
      · simpa using tendsto_const_nhds.add hd.neg
    exact h₁.prodMk_nhds h₂
  refine ⟨((Complex.equivRealProdCLM.symm.continuous.tendsto q).comp hV).congr fun n ↦
      Complex.equivRealProdCLM.symm_apply_apply _,?_,?_,?_⟩
  · intro n
    cases top <;> simp_all [v,cylindricalSignedComparableParameter,cylindricalSphereClearance]
  · intro n
    rw [boundarySourceAffine_comp_planeRescale]
    rw [boundaryAffine_eq_signed_planeRescale]
    have hC : (((v n).re : ℂ) + if top then Complex.I else 0) =
        LInv (boundarySourceAffine top q (c n)) := by
      apply Complex.ext
      · cases top <;> simp [v,cylindricalSignedComparableParameter,boundarySourceAffine,boundarySourceLinear_apply]
      · cases top <;> simp [v,cylindricalSignedComparableParameter,boundarySourceAffine,
          boundarySourceLinear_apply,hq,hcR n]
    rw [hC]
  · intro s n
    have hC : (((v n).re : ℂ) + if top then Complex.I else 0) =
        LInv (boundarySourceAffine top q (c n)) := by
      apply Complex.ext
      · cases top <;> simp [v,cylindricalSignedComparableParameter,boundarySourceAffine,boundarySourceLinear_apply]
      · cases top <;> simp [v,cylindricalSignedComparableParameter,boundarySourceAffine,
          boundarySourceLinear_apply,hq,hcR n]
    rw [cylindricalComparableCentre,hC]

/-- The exact signed comparable raw graph either has constant original
physical value or gives the original frozen disc with all trimmed
native tests. The caller must obtain the jets on a genuine compact
charge off any old intrusions; this lemma does not infer that from
untrimmed annulus mass. -/
theorem cylindrical_signed_comparable_intermediary_or_disc
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    {D' : ContinuationData Ω} (g : Gauge) (top : Bool) {q : R2}
    (hq : q.2 = if top then 1 else 0)
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hcR : ∀ n, (c n).im = 0)
    (hc : Tendsto c atTop (𝓝 0)) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    {K' lo' hi' : Set Target} (hK : IsCompact K')
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ s n) Floer.closedStrip K')
    (hData : SelectedBubbleGraphInput hω D' g u σ s (closedBall q 1) K')
    {Z : Finset ℂ} (hZ : (Z : Set ℂ) ⊆ HP) {Γ : ℂ → R2 × Target}
    (hGraph : CylindricalComparableGraph u σ s D' g top
      (fun n ↦ cylindricalSignedComparableParameter top q (c n) (d n)) d Z Γ)
    (hBr : FrozenPayloadClosedBrane hω (if top then hi' else lo'))
    (hTrace : ∀ z ∉ Z, z.im = 0 → (g (Γ z)).2 ∈ (if top then hi' else lo'))
    {B₀ : ℝ} (hB : ∀ᶠ n in atTop, (u (σ n)).energy ≤ B₀) :
    (∃ middle ∈ K', ∀ z ∈ HP \ (Z : Set ℂ), (g (Γ z)).2 = middle) ∨
      Nonempty (CylindricalComparableDiscCandidate u σ s D' top q lo' hi' K'
        (fun n ↦ cylindricalSignedComparableParameter top q (c n) (d n))
        d Z (fun z ↦ (g (Γ z)).2) B₀) := by
  obtain ⟨hv,hClear,_,_⟩ := cylindrical_signed_comparable_parameter top hq hcR hc hd₀
  exact cylindrical_comparable_intermediary_or_disc u σ s g top hq hv hd hd₀
    (Eventually.of_forall fun n ↦ (hClear n).symm) hK hConf hData hZ hGraph hBr hTrace hB

/-- An adjacent terminal on the same signed boundary chart would retain
the exact old physical centre and the actual retained level anchor.
This does not rule out a smaller charge at an old intrusion. -/
theorem frozen_anchored_no_cylindrical_signed_boundary_disc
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
    (inner : Fin N) {top : Bool} (hq : (p (Q.root inner)).2 = if top then 1 else 0)
    {c : ℕ → ℂ} {d : ℕ → ℝ}
    (hCentre : P.center inner = fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) +
      LInv (boundarySourceAffine top (p (Q.root inner)) (c n)))
    (hcR : ∀ n, (c n).im = 0) (hc : Tendsto c atTop (𝓝 0))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hInner : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0))
    (hAdj : ∀ j q, q ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0))
    {Z : Finset ℂ} {v : ℂ → Target} {B₀ : ℝ}
    (C : CylindricalComparableDiscCandidate u P.subsequence (a (level (Q.root inner)) ∘ R.select)
      (D' (Q.root inner)) top (p (Q.root inner)) (lo (Q.root inner)) (hi (Q.root inner))
      (K' (Q.root inner)) (fun n ↦ cylindricalSignedComparableParameter top (p (Q.root inner)) (c n) (d n))
      d Z v B₀) : False := by
  let q := p (Q.root inner)
  let s := a (level (Q.root inner)) ∘ R.select
  obtain ⟨hV,_,_,hEq⟩ := cylindrical_signed_comparable_parameter top hq hcR hc hd₀
  obtain ⟨hFence,hAnchor⟩ := cylindrical_comparable_disc_fence_and_anchor C hq hV hd hd₀
  have hOffset : Tendsto (fun n ↦ (C.chart.center n-P.center inner n)/(d n : ℂ))
      atTop (𝓝 (0:ℂ)) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [C.physical_centre,hEq s n,hCentre]
    change (0 : ℂ) = (((s n : ℂ)+LInv (boundarySourceAffine top q (c n)))-
      ((s n : ℂ)+LInv (boundarySourceAffine top q (c n))))/(d n : ℂ)
    rw [sub_self,zero_div]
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
    hAnchors inner hd hInner hAdj (Q.root inner) C.chart hFence hAnchor hRat hOffset hScale

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_signed_comparable_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_signed_comparable_parameter

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_anchored_no_cylindrical_signed_boundary_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_anchored_no_cylindrical_signed_boundary_disc

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_signed_comparable_intermediary_or_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_signed_comparable_intermediary_or_disc

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBoundaryResidualProbe.original_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBoundaryResidualProbe.original_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBoundaryResidualProbe.comparable_annulus_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBoundaryResidualProbe.comparable_annulus_charge

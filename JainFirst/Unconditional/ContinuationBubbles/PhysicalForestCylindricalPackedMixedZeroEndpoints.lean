module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroRays
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootProjection
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedRays
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonPackedChildRay
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedForestMarks

/-! Exact original signed parent and absolute-width sphere child rays. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.NativeInterface.V2 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 850000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {ι : Type} {D' : ι → ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {p : ι → R2} {lo hi K : ι → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

private theorem packed_zero_cast_mark
    {q : R2} {low high C : Set Target} {m : ℂ → Target} {S S' : Set ℂ}
    (h : S = S') {D' : ContinuationData Ω}
    (T : FrozenPayloadOnChart D' q low high C m S) :
    (h ▸ T : FrozenPayloadOnChart D' q low high C m S').payload.attachmentValue = T.payload.attachmentValue := by
  subst S'
  rfl

/-- At height zero the outer ray is in the actual old signed parent,
and the inner ray is in the exact old sphere, on any following
strict selection of the original compressed-clearance clocks. -/
theorem native_packed_mixed_zero_endpoints
    {η : ℝ} {P : PhysicalAffinePacking u η N}
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P) (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (actual : FrozenPayloadPackingActualMaps level a R)
    {inner parent : Fin N} {top : Bool} {z : ℂ} (hz : z.im = 0)
    (hRoot : Q.root parent = Q.root inner)
    (hPlane : (actual.shapes.shape inner).edge = none)
    (hEdge : (actual.shapes.shape parent).edge = some top)
    (Z : NativePackedMixedZeroSite P inner parent
      (a (level (Q.root inner)) ∘ R.select) (p (Q.root inner)) top z)
    {ν : ℕ → ℕ} (hν : StrictMono ν) :
    let root := Q.root inner
    let shift := a (level root) ∘ R.select
    let q := p root
    let ξ := Z.select ∘ ν
    let c n := P.center inner n-(shift n:ℂ)
    let parentRay (t : ℝ) := P.map parent (z+(t:ℂ))
    let childRay (t : ℝ) := P.map inner ((Z.child_orientation*t:ℝ):ℂ)
    P.map parent z ∈ (if top then hi root else lo root) ∧
    P.map parent z ∈ K root ∧ (Q.terminal inner).payload.attachmentValue ∈ K root ∧
    MapsTo parentRay univ (K root) ∧ MapsTo childRay univ (K root) ∧
    Tendsto parentRay (𝓝[>] 0) (𝓝 (P.map parent z)) ∧
    Tendsto childRay atTop (𝓝 (Q.terminal inner).payload.attachmentValue) ∧
    (∃ rA > (0:ℝ), ∀ t ∈ Ioo 0 rA,
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ ξ) (shift ∘ ξ) n
        (boundarySourceAffine top q (compactSignedNeckCenter top q (c (ξ n))+
          ((|P.scale parent (ξ n)| * t:ℝ):ℂ)))) atTop (𝓝 (parentRay t))) ∧
    (∃ rB : ℝ, ∀ t ≥ rB,
      Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ ξ) (shift ∘ ξ) n
        (L (c (ξ n)+((|P.scale inner (ξ n)| * t:ℝ):ℂ)))) atTop (𝓝 (childRay t))) := by
  let root := Q.root inner
  let q := p root
  let shift := a (level root) ∘ R.select
  let ξ := Z.select ∘ ν
  let c n := P.center inner n-(shift n:ℂ)
  let b n := compactSignedNeckCenter top q (c n)
  have hc (n : ℕ) : c n = Z.center n := by
    change P.center inner n-(shift n:ℂ) = _
    rw [Z.center_eq n]
    abel
  have hξ : StrictMono ξ := Z.strict.comp hν
  have hPlaneD : P.domain inner = univ :=
    (actual.shapes.shape inner).domain_eq.trans (congrArg compactRootDomain hPlane)
  have hEdgeD : P.domain parent = HP :=
    (actual.shapes.shape parent).domain_eq.trans (congrArg compactRootDomain hEdge)
  let TIn : FrozenPayloadOnChart (D' root) q (lo root) (hi root) (K root) (P.map inner) univ :=
    hPlaneD ▸ Q.terminal inner
  let TOut : FrozenPayloadOnChart (D' root) q (lo root) (hi root) (K root) (P.map parent) HP := by
    simpa only [root,hRoot,hEdgeD] using Q.terminal parent
  have hInMark : TIn.payload.attachmentValue = (Q.terminal inner).payload.attachmentValue :=
    packed_zero_cast_mark hPlaneD (Q.terminal inner)
  have hIMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner)
      (P.scale inner) (P.map inner) univ (P.attachment inner) := hPlaneD ▸ actual.maps inner
  have hOMap : NativePhysicalAffineMapReadback u P.subsequence (P.center parent)
      (P.scale parent) (P.map parent) HP (P.attachment parent) := hEdgeD ▸ actual.maps parent
  have hOffsets (n : ℕ) :
      LInv (boundarySourceAffine top q (b n)) + (shift n:ℂ) =
        cylindricalComparableCentre top shift Z.center n := by
    change originalMovingRootProjectedCentre top q shift (P.center inner) n = _
    rw [original_moving_root_projected_centre_eq_comparable top q Z.side,
      show (fun n ↦ P.center inner n-(shift n:ℂ)) = Z.center from funext hc]
  have hC : ∀ᶠ n in atTop, (LInv (boundarySourceAffine top q (b n))+
      (shift n:ℂ)).im = (P.center parent n).im := by
    filter_upwards [(actual.shapes.shape parent).literalEdge top hEdge] with n hn
    rw [hOffsets]
    cases top <;> simpa [cylindricalComparableCentre] using hn.symm
  have hRel : Tendsto (fun n ↦ (LInv (boundarySourceAffine top q (b n)) +
      (shift n:ℂ)-P.center parent n)/(P.scale parent n:ℂ)) atTop (𝓝 z) :=
    Z.outer_coordinate.congr fun n ↦ by rw [hOffsets]
  obtain ⟨hLabel,hParent,rA,hrA,hOut⟩ :=
    packed_boundary_parent_signed_ray_to_filled_mark TOut Z.side shift hOMap hC
      (P.scale_nonzero parent) Z.parent_sign hz hRel
  have hSign := hν.tendsto_atTop.eventually Z.child_sign
  obtain ⟨hChild,rB,hIn⟩ := packed_interior_child_abs_ray_to_infinity TIn
    (hIMap.refine hξ) (shift ∘ ξ) Z.child_orientation_value hSign
  rw [hInMark] at hChild
  have hzDom : z ∈ HP := by change 0 ≤ z.im; simp [hz]
  have hParentVal : P.map parent z ∈ K root := cylindrical_payload_chart_confined TOut hzDom
  have hParentK : MapsTo (fun t : ℝ ↦ P.map parent (z+(t:ℂ))) univ (K root) := by
    intro t _
    apply cylindrical_payload_chart_confined TOut
    change 0 ≤ (z+(t:ℂ)).im
    simp [hz]
  have hChildK : MapsTo (fun t : ℝ ↦ P.map inner ((Z.child_orientation*t:ℝ):ℂ)) univ (K root) :=
    fun _ _ ↦ cylindrical_payload_chart_confined TIn (mem_univ _)
  have hMarkK : (Q.terminal inner).payload.attachmentValue ∈ K root := by
    have h := (Q.terminal inner).confined
    generalize hb : (Q.terminal inner).payload = payload at h ⊢
    cases payload with
    | sphere f hN hP => exact h _
    | disc tp hp f hn hP => exact h (by simp [closedDisc])
  exact ⟨hLabel,hParentVal,hMarkK,hParentK,hChildK,hParent,hChild,
    ⟨rA,hrA,fun t ht ↦ (hOut t ht).comp hξ.tendsto_atTop⟩,⟨rB,hIn⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_packed_mixed_zero_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_packed_mixed_zero_endpoints

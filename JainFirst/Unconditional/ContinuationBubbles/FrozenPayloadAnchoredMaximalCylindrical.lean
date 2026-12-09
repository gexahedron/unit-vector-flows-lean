module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebaseCylindrical
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadAnchoredMaximal

/-! The literal retained cylindrical selection supplies a seed whose
threshold works for all possible future descendants of its actual roots. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 950000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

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
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))





/-- Match the literal selected initial physical bubbles with one maximal
packing anchored over the exact retained root and ordered level. The original ordered selection, root hypothesis,
physical curves, frozen branes and original marks remain available
on the common refinement. No descendant is assumed to exist. -/
theorem retained_cylindrical_maximal_anchored_payload_packing
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F)
    {δc δe B χ : ℝ} {Zc : Finset R2} {vc : R2 → Target}
    (hCentral : NativeSelectedBubbleWindows u S.subsequence (fun _ ↦ 0) δc Bret Zc vc)
    (sgn : {j : Fin (N + 1) // j ≠ S.zeroIndex} → Bool)
    (Z : {j : Fin (N + 1) // j ≠ S.zeroIndex} → Finset R2)
    (v : {j : Fin (N + 1) // j ≠ S.zeroIndex} → ℂ → Target)
    (Qw : {j : Fin (N + 1) // j ≠ S.zeroIndex} → Set R2)
    (Rw : {j : Fin (N + 1) // j ≠ S.zeroIndex} → ℝ)
    (hSigned : ∀ j, NativeEscapingProfile Aret
      (Lret (if sgn j then chordFinish else chordStart)) Uret Bret
        u S.subsequence (S.centre j) (sgn j) δe B χ (Z j) (v j) (Qw j) (Rw j) ∧
      NativeSelectedBubbleWindows u S.subsequence (S.centre j) δe Bret (Z j) (v j ∘ LInv))
    (C₀ : R2 → ℝ) (C₁ : {j : Fin (N + 1) // j ≠ S.zeroIndex} → R2 → ℝ)
    (hCap₀ : ∀ q ∈ Zc, NativeBubbleWindowAreaCap u S.subsequence (fun _ ↦ 0) q (C₀ q))
    (hCap₁ : ∀ j q, q ∈ Z j → NativeBubbleWindowAreaCap u S.subsequence (S.centre j) q (C₁ j q))
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    let Zall := orderedRootPunctures S.zeroIndex Zc Z
    let A (j : OrderedPhysicalRootSite Zall) := orderedRootAreaCaps S.zeroIndex C₀ C₁ j.1 j.2.1
    let D' (j : OrderedPhysicalRootSite Zall) : ContinuationData Ω :=
      if j.1 = S.zeroIndex then K.family.data c else ContinuationData.ofStripData Aret
    let sign (j : OrderedPhysicalRootSite Zall) : Option Bool :=
      if hj : j.1 = S.zeroIndex then none else some (sgn ⟨j.1,hj⟩)
    let lo (j : OrderedPhysicalRootSite Zall) :=
      Lret (cylindricalFrozenPayloadTime j.2.1 (sign j))
    ∃ (τ : ℕ → ℕ), StrictMono τ ∧
      ∃ (gap : FrozenPayloadRootGap D' (fun j ↦ j.2.val) lo (fun _ ↦ Uret) (fun _ ↦ Bret))
        (P : PhysicalAffinePacking u gap.η (Fintype.card (OrderedPhysicalRootSite Zall)))
        (site : Fin (Fintype.card (OrderedPhysicalRootSite Zall)) ≃ OrderedPhysicalRootSite Zall)
        (P' : FrozenPayloadPackingOn D' (fun j ↦ j.2.val) lo (fun _ ↦ Uret) (fun _ ↦ Bret) P),
        P'.root = site ∧ P.subsequence = S.subsequence ∘ τ ∧
        (∀ k, P.attachment k = ∅) ∧
        (∀ k,
          ∃ C : NativePhysicalRootChart u (S.subsequence ∘ τ) (S.centre (site k).1 ∘ τ)
            (site k).2.1 (A (site k)),
          P.center k = (fun n ↦ compactRootPhysicalCenter C.edge (S.centre (site k).1 (τ n))
            (C.center n)) ∧
          P.scale k = (fun n ↦ compactRootSignedScale C.edge (C.dilation n)) ∧
          P.map k = C.map ∧ P.domain k = C.domain ∧ C.domain = compactRootDomain C.edge ∧
          (∫ z in P.domain k, boundaryAreaDensity Ω (P.map k) (P.domain k) z) ≤ A (site k)) ∧
        ∃ (N' : ℕ) (R : PhysicalAffinePacking u gap.η N')
          (T : FrozenPayloadPackingTrimmed D' (fun j ↦ j.2.val) lo (fun _ ↦ Uret) (fun _ ↦ Bret) R)
          (A' : FrozenPayloadTrimmedPackingRetains (FrozenPayloadPackingTrimmed.ofFull P') T),
          Fintype.card (OrderedPhysicalRootSite Zall) ≤ N' ∧
          FrozenPayloadPackingNativeAnchors (fun j ↦ j.1) (fun i ↦ S.centre i ∘ τ) A' ∧
          FrozenPayloadAnchoredPackingCardMaximal (FrozenPayloadPackingTrimmed.ofFull P')
            gap (fun j ↦ j.1) (fun i ↦ S.centre i ∘ τ) N' := by
  obtain ⟨τ,hτ,gap,P,site,Q,hQsite,hP,hEmpty,hR⟩ :=
    retained_cylindrical_initial_payload_packing_with_domain hQ W s p b K c u S hCentral sgn Z v Qw Rw hSigned
      C₀ C₁ hCap₀ hCap₁
  refine ⟨τ,hτ,gap,P,site,Q,hQsite,hP,hEmpty,hR,?_⟩
  choose C hPC hPR hMap hPS hPE hCap using hR
  have hRoot (i) : Q.root i = site i := congrFun hQsite i
  exact exists_maximal_anchored_payload_packing_of_literal_roots Q gap
    (fun j ↦ j.1) (fun i ↦ S.centre i ∘ τ)
    (fun k ↦ (C k).edge) (fun k ↦ (C k).center) (fun k ↦ (C k).dilation)
    (fun k ↦ (C k).dilation_pos) (fun k ↦ (C k).dilation_zero)
    (fun k ↦ by rw [hRoot]; exact (C k).center_limit)
    (fun k ↦ by rw [hRoot]; exact (C k).edge_correct)
    (fun k n ↦ by rw [hRoot]; exact congrFun (hPC k) n)
    (fun k n ↦ congrFun (hPR k) n) (fun k ↦ (hPS k).trans (hPE k)) hB₀ hB

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_maximal_anchored_payload_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_maximal_anchored_payload_packing

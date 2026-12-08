module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentBoundary
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentAnchors
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.EscapingProfileRefinement

/-! The authentic retained data at the filled first-root value. In the
central branch the moving taper graph gauge is kept. At either signed
escaped end only the proved exact endpoint windows use the fixed gauge. -/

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

/-- Original fixed trace at a filled edge point, evaluated at that
point's own original longitudinal clock. -/
theorem cylindrical_original_root_filled_trace
    {Dx : ContinuationData Ω} {lo hi : ℝ → Set Target}
    {Z : Finset R2} {v w : R2 → Target} {K' : Set Target}
    (hFill : NativePunctureRemovalOutcome Dx lo hi K' Z v w)
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0) :
    w q ∈ if top then hi q.1 else lo q.1 := by
  cases top
  · have he : (q.1,(0 : ℝ)) = q := Prod.ext rfl hq.symm
    exact he ▸ hFill.lower_trace q.1
  · have he : (q.1,(1 : ℝ)) = q := Prod.ext rfl hq.symm
    exact he ▸ hFill.upper_trace q.1

/-- This invokes the actual moving central neck on the same further
original sequence, at the exact filled value. The taper remains the
one attached to the original selected family and direction. -/
theorem retained_cylindrical_central_filled_root_boundary_neck
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    (σ τ : ℕ → ℕ) {Z : Finset R2} {v w : R2 → Target}
    (hFill : NativePunctureRemovalOutcome (K.family.data c) (Lret ∘ stripParameter)
      (fun _ ↦ Uret) Bret Z v w)
    (top : Bool) {q : R2} (hqZ : q ∈ Z) (hq : q.2 = if top then 1 else 0) :
    CylindricalSelectedBoundaryNeck u (σ ∘ τ) (fun _ ↦ 0) Gmove Bret top q (w q) :=
  retained_cylindrical_central_boundary_neck hQ W s p b K c u (σ ∘ τ) top hq
    (hFill.confined (hFill.punctures_in_strip hqZ)) (cylindrical_original_root_filled_trace hFill top hq)

/-- The escaped root has exactly the original sign, lower endpoint
label and local end windows. It uses no global continuation-to-end
substitution outside those eventual exact translated windows. -/
theorem retained_cylindrical_escaping_filled_root_boundary_neck
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ τ : ℕ → ℕ} (hτ : StrictMono τ) {shift : ℕ → ℝ} {positive : Bool}
    {δ B χ : ℝ} {Z : Finset R2} {v : ℂ → Target} {w : R2 → Target} {Qw : Set R2} {Rw : ℝ}
    (hProfile : NativeEscapingProfile Aret
      (Lret (if positive then chordFinish else chordStart)) Uret Bret
        u σ shift positive δ B χ Z v Qw Rw)
    (hFill : NativePunctureRemovalOutcome (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret)
      Bret Z (v ∘ LInv) w)
    (top : Bool) {q : R2} (hqZ : q ∈ Z) (hq : q.2 = if top then 1 else 0) :
    CylindricalSelectedBoundaryNeck u (σ ∘ τ) (shift ∘ τ) Gfixed Bret top q (w q) :=
  retained_cylindrical_escaping_boundary_neck hQ W s p b K c u (hProfile.refine hτ) top hq
    (hFill.confined (hFill.punctures_in_strip hqZ)) (cylindrical_original_root_filled_trace hFill top hq)

/-- Interior version retaining the actual central moving comparison. -/
theorem retained_cylindrical_central_filled_root_interior_neck
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    (σ τ : ℕ → ℕ) {Z : Finset R2} {v w : R2 → Target}
    (hFill : NativePunctureRemovalOutcome (K.family.data c) (Lret ∘ stripParameter)
      (fun _ ↦ Uret) Bret Z v w)
    {q : R2} (hqZ : q ∈ Z) (hq : q ∈ openStrip) :
    CylindricalSelectedInteriorNeck u (σ ∘ τ) (fun _ ↦ 0) Bret q (w q) :=
  retained_cylindrical_central_interior_neck hQ W s p b K c u (σ ∘ τ) hq
    (hFill.confined (hFill.punctures_in_strip hqZ))

/-- Interior version on either true signed escape, on the same filled
level and transported exact original windows. -/
theorem retained_cylindrical_escaping_filled_root_interior_neck
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ τ : ℕ → ℕ} (hτ : StrictMono τ) {shift : ℕ → ℝ} {positive : Bool}
    {δ B χ : ℝ} {Z : Finset R2} {v : ℂ → Target} {w : R2 → Target} {Qw : Set R2} {Rw : ℝ}
    (hProfile : NativeEscapingProfile Aret
      (Lret (if positive then chordFinish else chordStart)) Uret Bret
        u σ shift positive δ B χ Z v Qw Rw)
    (hFill : NativePunctureRemovalOutcome (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret)
      Bret Z (v ∘ LInv) w)
    {q : R2} (hqZ : q ∈ Z) (hq : q ∈ openStrip) :
    CylindricalSelectedInteriorNeck u (σ ∘ τ) (shift ∘ τ) Bret q (w q) :=
  retained_cylindrical_escaping_interior_neck hQ W s p b K c u (hProfile.refine hτ) hq
    (hFill.confined (hFill.punctures_in_strip hqZ))

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_filled_root_boundary_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_filled_root_boundary_neck

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_filled_root_boundary_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_filled_root_boundary_neck

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_filled_root_interior_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_filled_root_interior_neck

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_filled_root_interior_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_filled_root_interior_neck

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_root_filled_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_original_root_filled_trace

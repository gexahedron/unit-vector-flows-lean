module

public import JainFirst.Unconditional.MovingTransitionIntegral.Application
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeGeometry

/-! The selected relative family, its actual planar projection and the original two boundary profiles. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingTransitionIntegral

open Floer
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

local notation "IR" => 𝓘(ℝ, R2)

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
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB


def tracePlane (D : Type) [Fintype D] :
    C^∞⟮(ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)),
      CobordismFixedBoundaryAmbient (D → UnitSphere); IR, R2⟯ :=
  ⟨fun x ↦ Complex.equivRealProdCLM x.1.1,
    Complex.equivRealProdCLM.contDiff.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)⟩

open Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving

variable
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef upper hUpper WB a forward

/-- Apply the limit theorem to any matched completed extraction of the
actual moving strips. The state-index restriction is unnecessary. -/
theorem selected_moving_transition_integral {T : ℕ → ℝ} (hn : ∀ m, 0 ≤ T m)
    {input output : HamiltonianChord Aret (Lret chordStart) Uret}
    (v : ∀ m, ContinuationStrip (datum (T m)) (track (T m)) (fun _ ↦ Uret)
      input.val output.val) :
    OnExtraction Kfirst.family Ksecond.family bfirst bsecond c (tracePlane RD)
      (WB).outgoingProfile (WB).incomingProfile forward v := by
  let Wb := NativeCylindricalAdmissible.bufferedWindow W
  have hf : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  have h₀ : ContDiff ℝ 1 Wb.outgoingProfile :=
    (contDiff_cylindricalTestProfile Wb.H (Wb.C+1)).of_le (by simp)
  have h₁ : ContDiff ℝ 1 Wb.incomingProfile :=
    (contDiff_cylindricalTestProfile Wb.H (-Wb.C-2)).of_le (by simp)
  have hK : IsCompact Bret := isCompact_cylindricalCompactPerturbationRegion edge Wb
  exact moving_transition_integral Kfirst.family Ksecond.family bfirst bsecond c hf (tracePlane RD)
    h₀ h₁ forward hn v hK (fun m _ _ ↦
      translatedData_uniform_confinement hQ W Kfirst Ksecond bfirst bsecond (hn m) c (v m) _)


end JainFirst.Unconditional.MovingTransitionIntegral

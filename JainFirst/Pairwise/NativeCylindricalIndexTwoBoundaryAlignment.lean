module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryFeatureReadout
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTails

/-!
# Align the original physical frames at the same cylindrical middle chord

The endpoint ambient matrices of each retained original frame are
constant on the full transverse face. Injectivity of the actual ambient
embedding derivative implies the same statement for the true native
frames. Consequently the two originally selected component frames align
in one fixed common Darboux chart by two computed fixed equivalences.
No alternate frame, trine transport, new tube or new weight is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace StripCompactness
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

section NativeFrame
variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  (i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W) {u : C(ChordInterval × ChordInterval,M)}
  (F : CobordismFixedBoundaryAmbientFrame i u)

/-- Read equality of the ORIGINAL physical frames from equality of their
actual centres and their embedded matrices. The embedding derivative is
injective, so there is no independent native-frame alignment premise. -/
theorem original_frame_eq_of_center_matrix_eq (p q : ChordInterval × ChordInterval)
    (hCenter : u p = u q) (hMatrix : F.matrix p = F.matrix q) (a : E) :
    (F.frame p a : E) = (F.frame q a : E) := by
  apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (u q)
  have hp := F.matrix_eq p a
  rw [hCenter] at hp
  exact hp.symm.trans ((congrArg (fun A : E →L[ℝ] W ↦ A a) hMatrix).trans (F.matrix_eq q a))
end NativeFrame

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryAlignmentExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "Fibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (D → EuclideanSpace ℝ (Fin 2)))

/-- The selected original frames at the matching full chord admit two
fixed actual equivalences whose common chart Jacobian is literally the
identity for EVERY transverse time. Both original component frames and
the chosen common chart are retained. -/
theorem selected_middle_frames_align
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ,Fibre) (Xₘ D) Fibre ∞)
    (hx : middle.val chordStart ∈ ψ.source) :
    let F := family D j₀ j₁ hRange₀ hRange₁ selection u
    let G := family D j₀ j₁ hRange₀ hRange₁ selection v
    ∃ (eL eR : Fibre ≃L[ℝ] Fibre), ∀ (t : ChordInterval) (a : Fibre),
      partialChartFrame ψ (middle.val chordStart) hx
        (F.frame.frame (chordFinish,t) (eL a)) = a ∧
      partialChartFrame ψ (middle.val chordStart) hx
        (G.frame.frame (chordStart,t) (eR a)) = a := by
  intro F G
  let mid := stripTransportMidpoint
  let B := partialChartFrame ψ (middle.val chordStart) hx
  have hU (t : ChordInterval) : u.map (chordFinish,t) = middle.val chordStart :=
    (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t)
  have hV (t : ChordInterval) : v.map (chordStart,t) = middle.val chordStart :=
    (v.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t)
  have hFL (t : ChordInterval) (a : Fibre) :
      (F.frame.frame (chordFinish,t) a : Fibre) = F.frame.frame (chordFinish,mid) a := by
    apply original_frame_eq_of_center_matrix_eq (cobordismFixedBoundary_fullAmbientInclusion D)
      F.frame (chordFinish,t) (chordFinish,mid) ((hU t).trans (hU mid).symm)
    simpa only [↓reduceIte] using (F.profile.matrix true).1 t
  have hGR (t : ChordInterval) (a : Fibre) :
      (G.frame.frame (chordStart,t) a : Fibre) = G.frame.frame (chordStart,mid) a := by
    apply original_frame_eq_of_center_matrix_eq (cobordismFixedBoundary_fullAmbientInclusion D)
      G.frame (chordStart,t) (chordStart,mid) ((hV t).trans (hV mid).symm)
    simpa only [Bool.false_eq_true,↓reduceIte] using (G.profile.matrix false).1 t
  let eL := ((show Fibre ≃L[ℝ] Fibre from F.frame.frame (chordFinish,mid)).trans B).symm
  let eR := ((show Fibre ≃L[ℝ] Fibre from G.frame.frame (chordStart,mid)).trans B).symm
  refine ⟨eL,eR,?_⟩
  intro t a
  constructor
  · change B (F.frame.frame (chordFinish,t) (eL a)) = a
    rw [hFL]
    exact ((show Fibre ≃L[ℝ] Fibre from F.frame.frame (chordFinish,mid)).trans B).apply_symm_apply a
  · change B (G.frame.frame (chordStart,t) (eR a)) = a
    rw [hGR]
    exact ((show Fibre ≃L[ℝ] Fibre from G.frame.frame (chordStart,mid)).trans B).apply_symm_apply a

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
